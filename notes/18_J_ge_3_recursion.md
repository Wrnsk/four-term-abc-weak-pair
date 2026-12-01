# The `|J| ≥ 3` recursion: a no-go for the simple reductions

Note 06 proves a conditional `n`-term bound for `n ≥ 5` under a partition
`{1,...,n} = I ⊔ J` with `|J| = 2`, `H` attained on `J`, and the
complementary sum `z = Σ_{i∈I} x_i` small.  The case `|J| ≥ 3` is left
open: the complementary equation

```
z + Σ_{j∈J} x_j = 0
```

has `|J| + 1` terms, so one would need an `(|J|+1)`-term bound, i.e. a
recursion.

This note records a simple no-go: the two natural reductions to
`|J| = 2` fail, with an explicit `n = 6` example.  It is a no-go for the
**reduction**, not a counterexample to the conjecture.

## 1. Setup

Let `n = 6`, `x_1, ..., x_6` be pairwise coprime nonzero integers with
sum zero, `H = max_i |x_i|`, and a partition `I ⊔ J` with `|J| = 3`.
Write

```
z = Σ_{i∈I} x_i = -Σ_{j∈J} x_j,
```

and suppose `H` is attained on `J` and `|z|` is small.

The two natural reductions to `|J| = 2` are:

1. **Pair reduction.**  Choose a pair `J' ⊂ J` with `|J'| = 2` and
   `H` still attained on `J'`.  The new complementary sum is

   ```
   z' = -Σ_{j∈J'} x_j = z + Σ_{j∈J \ J'} x_j.
   ```

   One needs `|z'|` small.

2. **Move reduction.**  Move one element `j ∈ J` (not the maximum) from
   `J` to `I`, so the new pair is `J' = J \ {j}`.  The new complementary
   sum is

   ```
   z' = z + x_j.
   ```

   One needs `|z'|` small.

## 2. The example

Take

```
(x_1, ..., x_6) = (17, -9, -7, -1, -1, 1),
J = {1,2,3},   I = {4,5,6}.
```

Then:

- the sum is zero;
- the `x_i` are pairwise coprime (the only repeated values are `±1`);
- `H = 17 = |x_1|`, attained on `J`;
- `z = -1 - 1 + 1 = -1`, so `|z| = 1`;
- with `τ = 1/2`,

  ```
  T(17) = 17 / exp( (log 17)^{1/2} · sqrt(log_2^* 17) ) ≈ 3.05,
  ```

  so `|z| = 1 ≤ T(17)`: the smallness hypothesis holds.

Now check the reductions.

**Pair reduction.**  A pair `J' ⊂ J` with `H` attained on `J'` must
contain the maximum `17`; the candidates are `{17,-9}` and `{17,-7}`.
Their sums are

```
17 + (-9) = 8,     17 + (-7) = 10,
```

so the complementary sums are `-8, -10`, both of absolute value `> T(17)`.
The third pair `{-9,-7}` is not a candidate: `H = 17` is not attained on
it.  Hence no pair `J'` with `H` on the pair side has a small
complementary sum.

**Move reduction.**  Moving a non-maximum element gives

```
z + (-9) = -10,      z + (-7) = -8,
```

both `> T(17)` in absolute value.  Moving the maximum `17` would lose the
condition `H` attained on `J` (the new pair has maximum `9`), so it is
not allowed.

Thus neither reduction produces a partition with `|J| = 2`, `H` on the
pair, and a small complementary sum.

## 3. Why this is not an accident

The move reduction has a simple averaging obstruction.  For `|J| = m`,

```
(1/(m-1)) Σ_{j∈J, j≠j*} (z + x_j)
    = z + (-z - x_{j*})/(m-1)
    = z(1 - 1/(m-1)) - x_{j*}/(m-1),
```

where `j*` is the index with `|x_{j*}| = H`.  This average is of size
about `H/(m-1)`, which is **large**, not small.  So there is no reason
for one of the `z + x_j` to be small; the example above realizes the
worst case.

The pair reduction is even less constrained: the sums `Σ_{j∈J'} x_j`
for pairs `J' ⊂ J` can all be large, as in the example.

## 4. Consequences

- For `τ = 1/2` (the case of notes 04/05/06), the `|J| ≥ 3` case is
  **not** reducible to `|J| = 2` by the obvious combinatorial
  operations.  The example is specific to this range: at `τ = 1`,
  `T(17) ≈ 0.94 < |z| = 1`, so it does not even satisfy (c).  For other
  `τ` one needs a different example or a direct check.
- A recursion, if it exists, needs a genuinely new hypothesis: a bound
  for `(m+1)`-term equations with a **small single term** (not a small
  pair sum), and it must handle the non-coprimality of `z` with the
  `x_j`, as well as the fact that the maximum may sit on the `J` side.
- The example is small (`H = 17`), so the conclusion of the `n`-term
  bound is trivial for it; the no-go concerns the **method**, not the
  truth of the bound.

## 5. Relation to the `H`-on-`I` no-go

Note 17 gives an analogous no-go for the `n = 5` case `H` on `I`: the
natural repartitioning fails.  Both notes point to the same phenomenon:
the smallness of a **sum** (pair, triple, or complementary sum) does not
automatically produce a small **pair** to which the three-term abc bound
applies.  The remaining cases need a different reduction, not a
repartitioning.

## 6. Next questions

1. Is there a version of the four-term bound that accepts a small
   **single term** (or a small sum of several terms) and non-coprime
   inputs?
2. Can one prove a direct `(|J|+1)`-term bound by induction, allowing a
   small singleton and controlling the radicals?
3. Computational search for larger `|J| ≥ 3` examples where all natural
   reductions fail, to see whether the obstruction is typical or
   sporadic.
