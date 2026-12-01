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

This note gives an **infinite family** of `n = 6`, `|J| = 3` tuples for
which the natural repartitioning to `|J| = 2` fails, for each fixed
`τ < 1` and all sufficiently large `H` in the family.  It is a no-go for
the reduction, not a counterexample to the conjecture.

## 1. Setup

Let `n = 6`, `x_1, ..., x_6` be pairwise coprime nonzero integers with
sum zero, `H = max_i |x_i|`, and a partition `I ⊔ J` with `|J| = 3`.
Write

```
z = Σ_{i∈I} x_i = -Σ_{j∈J} x_j,
```

and suppose `H` is attained on `J` and `|z|` is small.

A repartitioning to `|J| = 2` must choose a pair `J'` with `|J'| = 2`
and `H` attained on `J'`.  The new complementary sum is

```
z' = -Σ_{j∈J'} x_j.
```

One needs `|z'|` small.  For `|J| = 3`, moving one element `j` from `J`
to `I` is the same operation as choosing the pair `J' = J \ {j}`; there
is only one reduction, not two.

## 2. The family

For every integer `H ≡ 5 (mod 12)` with `H ≥ 5`, put

```
x_1 = H,
x_2 = -(H+1)/2,
x_3 = -(H-3)/2,
x_4 = -1,
x_5 = -1,
x_6 = 1,
J = {1,2,3},   I = {4,5,6}.
```

Then:

1. `x_1 + ... + x_6 = 0`;
2. `max_i |x_i| = H = |x_1|`;
3. the `x_i` are pairwise coprime;
4. `z := x_4 + x_5 + x_6 = -1`, so `|z| = 1`;
5. `x_4 + x_5 = -2`.

Indeed, (1) is
`H - (H+1)/2 - (H-3)/2 - 1 - 1 + 1 = H - (H-1) - 1 = 0`.
For (2), `(H+1)/2 < H` and `(H-3)/2 < H` for `H ≥ 5`.
For (3), `H ≡ 5 (mod 12)` is odd and `≡ 1 (mod 4)`; the two halves
`(H+1)/2 = 6k+3` and `(H-3)/2 = 6k+1` (with `H = 12k+5`) are odd and
differ by `2`, so they are coprime.  Also
`gcd(H, (H+1)/2) = gcd(H, H+1) = 1`, and
`gcd(H, (H-3)/2) = gcd(H, H-3) = gcd(H,3) = 1`, because `H ≡ 2 (mod 3)`.
Finally `±1` are coprime to everything.

For (4): `x_4+x_5+x_6 = -1`.

## 3. The no-go

Let `J'` be a pair with `H = max_{j∈J'} |x_j|`.  Such a pair must
contain `x_1`; write `J' = {1,k}` with `k ∈ {2,...,6}`.  The
complementary sum is

```
z' = -(x_1 + x_k).
```

The sums with `x_1` are

```
k = 2:   (H-1)/2,
k = 3:   (H+3)/2,
k = 4,5: H-1,
k = 6:   H+1,
```

whose minimum is `(H-1)/2`.

Let

```
T(H) = H / exp( (log H)^τ · sqrt(log_2^* H) ).
```

Fix `τ ∈ (0,1)`.  For all sufficiently large `H` (say `H ≥ H_0(τ)`):

- `(log H)^τ · sqrt(log_2^* H) > 1`, so `T(H) < H/e`;
- `(log H)^τ · sqrt(log_2^* H) < log H`, because
  `sqrt(log_2^* H) = o((log H)^{1-τ})`; hence `T(H) > 1`;
- and `(H-1)/2 > H/e` for `H ≥ 5`: equivalently `H(1-2/e) > 1`, and
  `1-2/e > 1/5`, so `H ≥ 5` suffices.

Hence

```
|z| = 1  ≤  T(H)  <  H/e  <  (H-1)/2  ≤  |z'|.
```

So `|z|` is small, but **no** pair `J'` with `H` attained on it has a
small complementary sum.  Pairs not containing `x_1` fail the condition
`H = max_{j∈J'} |x_j|` outright.  Therefore no repartitioning to
`|J| = 2` satisfies both (b) and (c) of note 06.

For each fixed `τ < 1` there are infinitely many `H ≡ 5 (mod 12)` with
`H ≥ H_0(τ)`, so this is an infinite family, not a single example.  The
`H = 17` tuple is the `τ = 1/2` instance (for `τ` close to `1` the
threshold `H_0(τ)` is larger, and `H = 17` may not qualify: at
`τ = 0.99`, `T(17) < 1 = |z|`).

The smallest member `H = 5` is a **universal witness** for every
`τ < 1`: `T(5) > 1` because `(log 5)^τ < log 5`, and
`2 = (H-1)/2 > 5/e > T(5)`.  So the family is not merely asymptotic;
`H = 5` already works for all `τ < 1`.

## 4. What this does and does not show

- It does **not** contradict the `n`-term conjecture or the conditional
  bound.  The tuples are legitimate; they simply fall outside the
  hypothesis of note 06 for every partition with `|J| = 2`.
- It does show that the **simple repartitioning** to `|J| = 2` is not
  available for `|J| = 3`, for each fixed `τ < 1` and all sufficiently
  large `H` in the family (not for every `H` at `τ` close to `1`).
- The note does not claim that no other reduction exists.  The four-term
  route applied to `(z, x_1, x_2, x_3)` fails here because all its pair
  sums are at least `(H-1)/2 > T(H)`; a genuinely new argument is
  needed.

## 5. Why the averaging heuristic is not a proof

A previous version of this note argued that the average of the values
`z + x_j` is of size `H/(m-1)`, hence "one of them cannot be small".
That is not a proof: a large mean does not preclude one small value
(e.g. `0.001` and `-18.001` have mean `-9`).  The correct statement is
the family above, which checks all pairs directly.

For `|J| = 3` one can say slightly more: if two different moves both
gave `|z + x_j| ≤ T`, then `x_{j*} = z + O(T)`, contradicting
`|x_{j*}| = H` for large `H`.  So at most one move can work — but one
move might still work, which is why the direct family check is needed.

## 6. Next questions

1. Is there a version of the four-term bound that accepts a small
   **single term** (or a small sum of several terms) and non-coprime
   inputs?
2. Can one prove a direct `(|J|+1)`-term bound by induction, allowing a
   small singleton and controlling the radicals?
3. Computational search for `|J| ≥ 4` examples where all natural
   reductions fail.
