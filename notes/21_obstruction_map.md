# The `n ≥ 5` open cases: an obstruction map

This note consolidates notes 17–20.  It does not prove a new bound; it
records what is proved, what is conditional, and exactly which input is
missing for the remaining cases of the conditional `n`-term theorem.

## 1. What is proved

For `n = 4`, the project proves (conditionally on the axiom
`theorem_2_2`, i.e. Theorem 2.2 of the paper; the paper derives it from
Matveev's linear forms, which are **not** formalized here) the sharpened
four-term bound with the radical
`R = rad(x_1 x_2 x_3 x_4)`, formalized in Lean
(`notes/04`, `notes/13`, `lean/FourTermABC`).

For `n ≥ 5`, note 06 proves a conditional bound under a partition
`{1,...,n} = I ⊔ J` with `|J| = 2`, `H` attained on `J`, and the
complementary sum `z = Σ_{i∈I} x_i` small.  The proof reduces to a
three-term abc triple and applies Theorem 2.2.

The remaining cases are:

1. `n = 5`, `|J| = 2`, but `H` attained on `I` (the triple side);
2. `|J| ≥ 3`.

## 2. Case `H` on `I`

Note 17 gives the explicit family, for primes `H ≡ 5 (mod 6)`, `H ≥ 11`,

```
(H, -(H-1)/2, -(H-3)/2, -3, 1).
```

It has `z = 2`, the small pair `(-3,1)`, and **every** pair containing
`H` has sum at least `(H+1)/2`.  For `τ = 1/2` and `H ≥ 11`,
`T(H) < H/2 < (H+1)/2`, so no repartitioning with `H` on the pair side
satisfies the smallness hypothesis.  For general `τ < 1` the same holds
for `H ≥ H₀(τ)`.  The `H = 5` member is not a witness (`z = 2 > T(5)`).

The obstruction is not confined to the trivial regime `R ≥ H` (where
the Corollary 2 form is easy).  Note 17 also gives `R < H` examples,
found by a restricted smooth search:

```
(32, -27, -1, -5, 1),        z = 4,  R = 30;
(256, -243, -11, -1, -1),    z = 2,  R = 66;
(1024, -289, -729, -5, -1),  z = 6,  R = 510.
```

At `τ = 1/2` the smallest pairs with `H` are `5, 13, 295`, all above
`T(H)`.  At `τ = 3/4`, the tuple `(32768, -32761, -5, -1, -1)` is a
**non-smooth** `R < H` obstruction (`T ≈ 4.65`, `z = 2`, smallest pair
`7`, `R = 1810`).

Note 19 analyses the natural small-singleton reduction: the triple

```
(-z) + x_1 + (x_2+x_3) = 0
```

has a small term `-z`, but Theorem 2.2 then involves the radical

```
R'' = rad(z · x_1 · (x_1 - z)),
```

and `x_1 - z` can contain primes not in `R`.  Two of the first three
`R < H` examples have `R'' > R` (`254 > 66`, `3054 > 510`); the first,
`H = 32`, has `R'' = 14 < R = 30`.  In those three examples the triple
also fails coprimality (`gcd(z,x_1) > 1`).

Note 20 turns this into a conditional lemma.  After dividing by
`d = gcd(z,x_1)` (which handles the `gcd > 1` examples) and normalising
`x_1 = H > 0`, if `z ≠ 0`, `|z| ≤ H^{1-η}` (`0 < η < 1`), and

```
R'' ≤ C R          (or   R'' ≤ R^{1+o(1)}),
```

then

```
log H ≤ exp(C_1 F(R)),      C_1 = C_1(η,C,κ,c_0).
```

So the `H`-on-`I` case is reduced to this radical estimate **together
with** `z ≠ 0`, `|z| ≤ H^{1-η}`, and the `F(C R)` comparison; it is
sufficient, not claimed necessary.  Numerically the ratio is not
bounded by a small constant: family A gives `6.877`, `17.356`, and
`58.289`, and family B gives `153.374` (note 19).  This refutes a
uniform **constant** `C`, but not the weaker `R'' ≤ R^{1+o(1)}`: the
examples have exponents `≈ 1.066` and `≈ 1.185`, compatible with
`o(1)`.
Whether the ratio is unbounded is open; a uniform bound would be a
number-theoretic statement about smooth consecutive numbers (an
`S`-unit-type condition), not a combinatorial one.

## 3. Case `|J| ≥ 3`

Note 18 gives an infinite family for `H ≡ 5 (mod 12)`, `H ≥ 5`:

```
(H, -(H+1)/2, -(H-3)/2, -1, -1, 1),      J = {1,2,3},  z = -1.
```

It is pairwise coprime, has `H` on `J`, and every pair containing `H`
has sum at least `(H-1)/2`.  For each fixed `τ < 1` and `H ≥ H₀(τ)`,

```
1 = |z| ≤ T(H) < H/e < (H-1)/2 ≤ |z'|,
```

so no repartitioning to `|J| = 2` works.  The `H = 5` member is a
universal witness for every `τ < 1`.

For `|J| = 4`, note 28 shows that even when a pair containing `H` has
a small sum (so the complementary pair also has a small sum), the
natural zero-sum quadruple `(a,b,z,c+d)` is not pairwise coprime: in a
pairwise-coprime zero-sum sextuple all terms are odd, so `z` and
`c+d` are even.  Hence the four-term lemma does not apply; a
non-coprime four-term lemma with small auxiliary terms would be
needed.  This is a different obstruction from the `|J| = 3` case.

For `|J| = 3`, "choose a pair" and "move one element" are the same
operation; there is only one repartitioning to test.  The note checks
all five pairs containing `H` and retracts an earlier averaging
heuristic (a large mean does not preclude one small value).

Note 24 observes that the complementary equation is already a
three-term equation:

```
z + a - (z+a) = 0,        R'' = rad(z · a · (z+a)),
```

with `a` the maximal `J`-term (after relabelling) and `b+c = -(z+a)`.
After dividing by `d = gcd(z,a)` as in note 20, the divided triple is
coprime.  So `|J| = 3` is not a separate combinatorial problem, but it
is **not** automatically the coprime case: it reduces to the same
radical estimate `R'' ≤ C R`, `(W)`, the `F(C R)` comparison, and the
return `H ≤ c*d`, `d ≤ H^{1-η}`.  For `|J| ≥ 4` such a three-term
grouping needs a sum of three or more `J`-terms, and the new-radical
problem returns.

## 4. The common pattern

In both cases, a **small sum** (a triple sum `z`, or a complementary sum
`z`) does not produce a **small pair** to which the four-term or
three-term abc bound applies.  The natural reductions either:

- lose the condition `H` on the small side (note 17 repartitioning), or
- introduce an auxiliary term whose radical is not controlled by `R`
  (note 19: `x_1 - z` and `rad(z)`; note 17 §5, item 1: the
  non-coprime four-term route, a different attempt).

This is the same wall in two guises.  The four-term lemma avoids it
because all three terms of its abc triple are original `x_i`, so their
radical divides `R` by pairwise coprimality.  A small singleton, or a
sum of three or more terms, does not have this property.  Note 27
makes this systematic: every regrouping into an abc equation either
loses `H` or produces an auxiliary sum.

## 5. What is missing

For `H` on `I`, the missing input is the radical estimate

```
R'' = rad(z · x_1 · (x_1 - z)) ≤ C R
```

(or `R'' ≤ R^{1+o(1)}`).  This is a number-theoretic estimate about
radicals of differences, related to smooth consecutive numbers.  It is
not a consequence of Theorem 2.2 or of pairwise coprimality.

For `|J| ≥ 4`, the missing input is a genuinely new reduction: a bound
for `(|J|+1)`-term equations with a small **single term** and controlled
auxiliary radicals, or an induction that avoids the repartitioning.
The `|J| = 3` case is reduced to the same barrier as `H`-on-`I` in
note 24, with the division by `d = gcd(z,a)`.

## 6. Status table

| Case | Status | Missing input |
|---|---|---|
| `n = 4` | Lean-proved, conditional on `theorem_2_2` | Matveev (Theorem 2.2) |
| `n = 5`, `|J| = 2`, `H` on `J` | note 06, conditional | Theorem 2.2 |
| `n = 5`, `H` on `I` | no-go for repartitioning; conditional on `R''≤CR` (plus `z≠0`, `|z|≤H^{1-η}` or `(W)`, `F(CR)` comparison) | radical estimate, `(W)`/smallness, `F` comparison, and the `H≤c*d` link |
| `|J| = 3` | no-go for repartitioning; same radical barrier as `H`-on-`I` (note 24) | radical estimate, `(W)`, `F` comparison, `H≤c*d` |
| `|J| ≥ 4` | no-go for simple repartitioning | new reduction |

The Lean development covers `n = 4`, the abstract transfer
`conditional_triple_bound_rad` (which assumes `(W)`, not note 20's
power-saving hypothesis), the `n = 5` definitions and reduction
(`N5Basic.lean`, `N5Triple.lean`), the Step-5 log return
`conditional_n5_log`, and `conditional_n5_log_compare` (which takes
the comparison `F R' ≤ c1 * F R` for arbitrary `c1 > 0` as an explicit
hypothesis).
It does **not** state the intended conditional `n = 5` theorem with
`R'' ≤ C₀ R`; the `F(C₀R) ≤ C₁(C₀)F(R)` comparison, the `(W)`
transfer, and the link `H ≤ c*d`, `d ≤ H^{1-η}` are unproved inputs.
`(W)`, `H ≤ c*d` and `d ≤ H^{1-η}` are explicit hypotheses in the
interfaces.  Formally, the only unproved Lean **axiom** is
`theorem_2_2`; these inputs are unproved hypotheses, not axioms.

## 7. Recommendations

1. The `H`-on-`I` case should be attacked through the radical estimate
   `R'' ≤ C R` (or a restricted version), not through more
   repartitioning.
2. The `|J| ≥ 4` case needs a new lemma, not a case split; the infinite
   family of note 18 shows that the obvious reductions are unavailable.
   For `|J| = 3` the reduction of note 24 applies, with the `d`-division.
3. A Lean formalization of the conditional `n = 5` theorem, with
   `R'' ≤ C R` as an explicit hypothesis, is feasible but still needs
   the `F(C R)` comparison, the `(W)` transfer, and the `H≤c*d` link;
   these are analytic/compactness and arithmetic inputs, not pure
   engineering.
