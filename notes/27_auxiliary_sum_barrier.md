# Regrouping does keep `H`: the 2+2+1 reduction

An earlier version of this note claimed that every regrouping of the
five terms either loses `H` or introduces an uncontrolled auxiliary
sum.  That claim is **false**.  The `2+2+1` regrouping keeps `H` in a
singleton block and reduces the problem to a three-term theorem whose
radical is `rad(H·(H−z))`, not a sum of size `H`.

This note records the correction.

## 1. The 2+2+1 regrouping

```
x_1 + x_2 + x_3 = z,        x_4 + x_5 = -z,        |z| small.
```

Group the terms as

```
{x_1},   {x_2, x_3},   {x_4, x_5}.
```

The three block sums are

```
x_1,        x_2+x_3 = z - x_1 = -(x_1-z),        x_4+x_5 = -z.
```

They sum to zero:

```
x_1 + (x_2+x_3) + (x_4+x_5) = 0.
```

Assume `z>0` (the prime family has `z=2`); if `z<0`, then
`|x_2+x_3|=|z-x_1|` can exceed `H`, and one orders the three absolute
values as in note 20.  The small block is `x_4+x_5=-z`.

The block triple need not be pairwise coprime even when the original
terms are.  After dividing by `d=gcd(z,x_1)` as in note 20, the
divided triple is pairwise coprime, and `R_bc` below is an upper bound
for its theorem radical.  With this division, the three-term theorem
applies to the triple with small term `|z|` and the two large terms
`x_1` and `x_2+x_3`.  Its radical is

```
R_bc = rad( x_1 · (x_2+x_3) ) = rad( x_1 · (x_1-z) ).          (27.1)
```

The small term `z` is **not** in `R_bc`.

## 2. Consequences

- `H` is bounded by Theorem 2.2 in terms of `R_bc`:
  `log(H/|z|)/log_2^*(H) ≤ exp(κF(R_bc))`.
- The missing input is the **quadratic** radical estimate
  `R_bc ≤ C R²` (H1_2, note 39), where `R = rad(x_1...x_5)`.  The
  linear `R_bc≤C R` is not refuted but only has a large lower bound
  (note 37).  The quadratic form is **weaker** than the old estimate
  `rad(z·x_1·(x_1-z)) ≤ C R`, because `R_bc` excludes the factor
  `rad(z)` and the bound is quadratic.
- In the prime family `z=2`, `R_bc = rad(H(H-2))`, and
  `R = H·rad((H-1)/2)·rad((H-3)/2)·rad(3)`.  The ratio is
  `rad(H-2)/(3·rad((H-1)/2)·rad((H-3)/2))`; the old factor `2` from
  `rad(z)=2` is absent.

## 3. The H=17 example

```
(17, -8, -7, -3, 1),    z = 2,    R = rad(17·8·7·3) = 714.
```

The 2+2+1 regrouping is

```
17 + (-15) + (-2) = 0,
```

with `x_1=17`, `x_2+x_3=-15`, `x_4+x_5=-2`.  The theorem radical is

```
R_bc = rad(17·15) = 255 ≤ R = 714.
```

So the regrouping does **not** lose `H`, and the radical is controlled
in this example.  The earlier note's `R''=510` was the overestimate
`rad(z·x_1·(x_1-z)) = 2·255`, not the theorem's radical.

For `H=13721`, `R_bc/R = 3.438 > 1`; the radical can exceed `R`, but
only by a constant in this example.  The correct obstruction is the
quadratic estimate `R_bc ≤ C R²` (H1_2, note 39); the linear form only
has a large lower bound (note 37).  It is not an absolute "new radical".

## 4. What is still true

- Some regroupings (e.g. those that put `H` in a block of size `>1`)
  do create auxiliary sums and may lose `H`.
- The `2+2+1` regrouping is the one that keeps `H` and produces a
  three-term theorem; it is the reduction used in notes 19/20.
- The remaining gap is the radical estimate for `R_bc`, which is the
  S-unit-type problem of notes 19/26.

The earlier "auxiliary-sum barrier" was a mislabeling: the auxiliary
sum `x_2+x_3` appears as the **middle** term of the theorem, and the
small term is `z`; the theorem's radical is the product of the two
large terms, not the whole triple.
