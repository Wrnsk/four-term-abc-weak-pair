# A partition caution for H1

An earlier version of this note claimed that H1 is false, using the
family `(1,1,2^m,-1,-(2^m+1))`.  That conclusion was **wrong**: the
family has a nonzero small pair containing `H`, so the reduction uses
that pair and gives `R_bc≤R`, not the huge ratio.

This note records the correction.

## 1. The family

```
(1, 1, 2^m, -1, -(2^m+1)),        H = 2^m+1.
```

It has the nonzero small pair `(1,1)` with sum `2`, and also the
nonzero small pair

```
(2^m, -(2^m+1)),        sum = -1,
```

which **contains `H`**.

## 2. The wrong partition

Using `M = (1,1)` (so `H` is off the pair) gives

```
R = 2·rad(H),        R_bc^+ = rad(H(H+2)),
R_bc^+/R = rad(2^m+3)/2,
```

which reaches `17 179 869 185.5` at `m=35`.  But this is not the
partition chosen by the reduction, because a small pair containing `H`
exists.

## 3. The correct partition

Use `L = {2^m, -(2^m+1)}` containing `H`; the complement is
`M = {1,1,-1}`, with `z = 1`.  The universal triple is

```
z + a + w = 1 + (-(2^m+1)) + 2^m = 0,
a = -(2^m+1),  w = 2^m.
```

Its theorem radical is

```
R_bc = rad(H·2^m) ≤ R,
```

so `R_bc/R = 1`.  The tuple is covered by the small-pair-containing-`H`
case (notes 06/28/29).

## 4. Consequence

- The family does **not** refute H1.
- H1 is the estimate for the case where `H` is **off every small
  pair**.  In this family `H` is on a nonzero small pair, so the case
  does not apply.
- H1 is **not refuted**; note 37 gives a different valid family
  `(1,1,H,-2^a,-3^b)`, with `H` off every small pair, whose ratio
  `3.7·10^8` is a **lower bound** on the constant.  The ratio above is
  a warning about choosing the wrong
  partition, not the refutation.
