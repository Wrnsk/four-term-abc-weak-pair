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

The current reduction (notes 24/28/29) covers all `n ≥ 5` tuples with
a **nonzero** small pair: they reduce to the single estimate
`R_bc^+ = rad(a(a+z)) ≤ C R` (H1).  The **linear** H1 is not
refuted: the valid family `(1,1,H,-2^a,-3^b)` gives
`rad(2^a+3^b)/6`, reaching `3.7·10^8` (a lower bound on `C`, not a
refutation).  The **quadratic** H1_2 (`≤C R^2`) is open, sufficient
(note 39), and not refuted (`Q≈793` observed; a finite `Q` does not
refute an existential constant).  The `z=0` case is separate: for
`n=5`, linear H1_0 has the lower bound `1.86·10^8` (note 38), and
quadratic H1_0_2 is open and sufficient, so the case is open
(note 32); `n≥6` descends to a subproblem of the no-small-pair core
(note 33).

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

At `τ = 1/2`, for `H=32,256,1024` the smallest pairs with `H` are
`5,13,295`, all above `T(H)`.  At `τ = 3/4`, the tuple `(32768, -32761, -5, -1, -1)` is a
**non-smooth** `R < H` obstruction (`T ≈ 4.65`, `z = 2`, smallest pair
`7`, `R = 1810`).

Note 19 analyses the natural small-singleton reduction: the triple

```
(-z) + x_1 + (x_2+x_3) = 0
```

has a small term `-z`, but Theorem 2.2 then involves the radical
`rad(bc)`, i.e.

```
R_bc = rad(x_1 · (x_1 - z)),
```

not `rad(z·x_1·(x_1-z))`.  The old `R'' = rad(z·x_1·(x_1-z))` is the
upper bound `rad(z)·R_bc`.  The auxiliary `x_1-z` can contain primes
not in `R`; the question is whether `R_bc ≤ C R`.

Note 20 turns this into a conditional lemma.  After dividing by
`d = gcd(z,x_1)` (which handles the `gcd > 1` examples) and normalising
`x_1 = H > 0`, if `z ≠ 0`, `|z| ≤ H^{1-η}` (`0 < η < 1`), and

```
R_bc ≤ C R          (historical linear form;
                     the current quadratic form is R_bc ≤ C R², note 39),
```

then

```
log H ≤ exp(C_1 F(R)),      C_1 = C_1(η,C,κ,c_0).
```

So the `H`-on-`I` case is reduced to this radical estimate **together
with** `z ≠ 0`, `|z| ≤ H^{1-η}`, and the `F(C R)` comparison
(historical; the current quadratic comparison `F(C R²)` is note 39);
it is
sufficient, not claimed necessary.  Numerically the ratio is not
bounded by a small constant: family A gives `3.438`, `8.678`, and
`29.145`, and family B gives `153.374` (note 19).  This refutes a
uniform **constant** `C` below `153.374`, but not the weaker
`R_bc ≤ R^{1+o(1)}`: the examples have exponents `≈ 1.055` and
`≈ 1.185`, compatible with `o(1)`.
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

For `|J| = 4`, note 28 gives a **positive** reduction when a pair
containing `H` has a small sum `s`: the triple `(s,-a,-b)` is
pairwise coprime, and Theorem 2.2 applies directly.  The theorem
radical is `R_bc = rad(|a|·|b|) ≤ R`; the small sum `s` is **not** in
the radical, so there is no `rad(s)` or `R·|s|` factor.  The full
quadruple `(a,b,z,c+d)` need not be pairwise coprime; that parity
issue only affects the complement case, which is not used because `H`
is on the pair.

For `|J| = 3`, "choose a pair" and "move one element" are the same
operation; there is only one repartitioning to test.  The note checks
all five pairs containing `H` and retracts an earlier averaging
heuristic (a large mean does not preclude one small value).

Note 24 observes that the complementary equation is already a
three-term equation:

```
z + a - (z+a) = 0,        R_bc = rad(a · (z+a)),
```

with `a` the maximal `J`-term (after relabelling) and `b+c = -(z+a)`.
After dividing by `d = gcd(z,a)` as in note 20, the divided triple is
coprime.  So `|J| = 3` is not a separate combinatorial problem, but it
is **not** automatically the coprime case: it reduces to the same
**quadratic** radical estimate `R_bc ≤ C R²` (H1_2, note 39), `(W)`,
and the return `H ≤ c*d`, `d ≤ H^{1-η}`.  The linear form is
historical; it only has a large lower bound (note 37).  For `|J| = 4`, note 28 gives a
positive subcase when a pair containing `H` has small sum; if no such
pair exists, the triple `(z,a,-(a+z))` reduces the complement to the
same **quadratic** estimate `rad(a(a+z))≤C R²` (H1_2, note 39).

## 4. The common pattern

In both cases a **small sum** (a triple sum `z`, or a complementary sum
`z`) can serve as the **small term** of a three-term abc equation.
The issue is not the absence of a small term, but the radical of the
two large terms:

- in `H`-on-`I`, the large terms are `x_1` and `x_1-z`, so the theorem
  radical is `R_bc=rad(x_1(x_1-z))`; it may exceed `R`;
- in `|J|=3`, the large terms are `a` and `z+a`, so
  `R_bc=rad(a(z+a))`; again an auxiliary sum appears;
- in `|J|=4` with a small pair containing `H`, the theorem radical is
  `rad(ab)≤R`, so this subcase is **reduced** (note 28).

The four-term lemma avoids the issue in its small-pair case because
the theorem radical `rad(bc)` excludes the small pair sum; it does not
require all four terms to be original in the abc triple.  Note 27's
earlier claim that every regrouping loses `H` was false: the `2+2+1`
regrouping keeps `H` and gives `R_bc=rad(x_1(x_1-z))`.

## 5. What is missing

For `H` on `I`, the missing input is the **quadratic** radical
estimate

```
R_bc = rad(x_1 · (x_1 - z)) ≤ C R²
```

(H1_2, note 39).  The linear form `≤C R` is not refuted, but only has
a large lower bound (note 37).  This is a number-theoretic estimate
about radicals of differences, related to smooth consecutive numbers.
It is not a consequence of Theorem 2.2 or of pairwise coprimality.

For every `|J| ≥ 3` with a nonzero small pair, note 29 gives one
universal triple and the same estimate H1.  Linear H1 is **not
refuted** (lower bound `3.7·10^8`, note 37); quadratic H1_2 (`≤C R^2`)
is **open** and sufficient (note 39).  There is no separate `|J|`
case.  The `|J| = 4` small-pair subcase is stronger
(`R_bc=rad(ab)≤R`, note 28).  The `z=0` case is separate: `n=5` is
open; linear H1_0 has the lower bound `1.86·10^8`, quadratic H1_0_2 is
open
(note 38); `n≥6` descends to a subproblem of the no-small-pair core.

## 6. Status table

| Case | Status | Missing input |
|---|---|---|
| `n = 4` | Lean-proved, conditional on `theorem_2_2` | Matveev (Theorem 2.2) |
| `n ≥ 5`, nonzero small pair | general triple `z+a+w=0` (note 29); `|J|=2`/`|J|=4` small-pair subcases stronger (notes 06/28).  Linear H1 not refuted (lower bound); quadratic H1_2 open and sufficient (note 39) | `R_bc^+≤C R^2` (H1_2) |
| `n = 5`, zero small pair (`z=0`) | pair `{1,-1}`; naive Theorem 2.2 on the remaining triple bounds only `c/a`, not `H`; linear H1_0 not refuted (lower bound), quadratic H1_0_2 open and sufficient | **open**; H1_0_2 or different argument (note 32) |
| `n ≥ 6`, zero small pair (`z=0`) | remove `{1,-1}` pairs to a zero-pair-free core (note 33); the uncovered case descends to a subproblem of the no-small-pair problem (one-way, not equivalent) | no-small-pair case |

The Lean development covers `n = 4`, the abstract transfer
`conditional_triple_bound_rad` (which assumes `(W)`, not note 20's
power-saving hypothesis), the `n = 5` definitions and reduction
(`N5Basic.lean`, `N5Triple.lean`), the Step-5 log return
`conditional_n5_log`, and `conditional_n5_log_compare` (which takes
the comparison `F R' ≤ c1 * F R` for arbitrary `c1 > 0` as an explicit
hypothesis).
It does **not** state the intended conditional `n = 5` theorem with
`R_bc ≤ C₀ R²` (H1_2); the `F(C₀R²) ≤ C₂(C₀)F(R)` comparison is
proved on paper (note 39) but not formalized, while the `(W)` transfer
and the link `H ≤ c*d`, `d ≤ H^{1-η}` are unproved inputs.
(The Lean interfaces use the stronger hypothesis `rad(a*b*c) ≤ R`, an
upper bound for `R_bc`; this is sufficient but not sharp.)
`(W)`, `H ≤ c*d` and `d ≤ H^{1-η}` are explicit hypotheses in the
interfaces.  Formally, the only unproved Lean **axiom** is
`theorem_2_2`; these inputs are unproved hypotheses, not axioms.

## 7. Recommendations

1. Linear H1 is **not refuted**: the valid family
   `(1,1,H,-2^a,-3^b)` gives `rad(2^a+3^b)/6`, reaching `3.7·10^8`, a
   lower bound on `C`.  The quadratic H1_2 (`≤C R^2`) is **open**,
   sufficient (note 39), and not refuted (`Q≈793` observed; a finite
   `Q` does not refute an existential constant).  Linear H1_0 has the
   lower bound `1.86·10^8` (note 38), while quadratic H1_0_2 is open
   and sufficient.
   The radical route survives in quadratic form; for `n=5`, `z=0` is
   open (note 32); for `n≥6`, `z=0` descends to a subproblem of the
   no-small-pair core (note 33).
2. Note 29 gives one small-singleton triple for this regime; there is
   no separate `|J|` combinatorial case there.  The `|J|=2` and
   `|J|=4` small-pair subcases are stronger (`R_bc≤R`, notes 06/28).
   Note 30 states the resulting conditional `n≥5` theorem.
3. A Lean formalization of the conditional `n = 5` theorem, with
   `R_bc ≤ C R²` (H1_2) as an explicit hypothesis, is feasible but
   still needs the `(W)` transfer and the `H≤c*d` link; the `F(CR²)`
   comparison is proved (note 39).  These are arithmetic/analytic inputs, not pure
   engineering.
