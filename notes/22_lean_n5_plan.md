# Lean plan: the conditional `n = 5` theorem

> **Status note.**  This plan predates the quadratic reversal.  The
> current intended Lean target is `R_bc ≤ C₀ R²` (H1_2) with the
> comparison `F(C₀R²)≤C₂(C₀)F(R)` from note 39; the linear
> `R_bc≤C₀R`/`F(C₀R)` lines below are historical.

A **related abstract `(W)`-transfer** (not note 20's power-saving lemma)
is formalized in `lean/FourTermABC/ConditionalSingleton.lean`:

- `conditional_triple_bound`: from `rad (b*c) ≤ R`;
- `conditional_triple_bound_rad`: from `rad (a*b*c) ≤ R`.

Both take a pairwise coprime triple `a + b = c` satisfying `(W)` and
produce `log c ≤ exp(C F R)`.

This note plans the remaining `n = 5` instantiation:

```
x₀ + x₁ + x₂ + x₃ + x₄ = 0,
H = max_i |x_i|,   H attained on I = {0,1,2},
z = x₀ + x₁ + x₂,   |z| small,
d = gcd(z, x₀),
R_bc = rad(x₀ · (x₀ - z)),      R'' ≤ rad(z) · R_bc (upper bound).
```

The target is

```
log H ≤ exp(C F R),   assuming R_bc ≤ C₀ R.
```

## Stage 1 (done): definitions

`lean/FourTermABC/N5Basic.lean`:

- `PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄`;
- `maxAbs5 x₀ x₁ x₂ x₃ x₄`;
- `maxAbs5_eq`: the maximum is one of the five absolute values;
- `natAbs_le_maxAbs5`: every `|x_i|` is at most `maxAbs5`.

## Stage 2 (done): the zero-sum triple

For `z x y : ℤ` with `-z + x + y = 0` and `z, x, y ≠ 0`, produce
`a b c : ℕ` with

```
0 < a, 0 < b, 0 < c,
a + b = c,
c = max (max z.natAbs x.natAbs) y.natAbs,
{a, b} = {the other two absolute values}.
```

Proof: sign analysis.  The largest absolute value equals the sum of the
other two; this is the three-term analogue of
`natAbs_eq_add_of_natAbs_add_lt` in `Reduction.lean`.  No coprimality is
used at this stage.

Formalized in `N5Triple.lean` as `natAbs_eq_add_of_add_eq_zero` and
`exists_abc_of_add_eq_zero`.

## Stage 3 (done): division by `d = gcd(z, x₀)`

Define

```
d : ℕ := Nat.gcd z.natAbs x₀.natAbs,
Z : ℤ := z / d,   X : ℤ := x₀ / d,   Y : ℤ := (x₁ + x₂) / d.
```

Prove:

- `d ≠ 0` (from `z ≠ 0`);
- `z ≠ x₀` (otherwise `Y = 0` and the triple is degenerate);
- `-Z + X + Y = 0` (integer division; `x₁+x₂ = z-x₀`);
- `IsCoprime Z X`, `IsCoprime Z Y`, `IsCoprime X Y`.

The coprimality lemmas are the main work: after dividing by the gcd, the
three terms are pairwise coprime.  Mathlib's `Int.gcd`/`Nat.gcd`
division lemmas should cover `gcd(Z,X)=1`; for `Y` use
`Y = Z - X` and `gcd(Z, Z-X) = gcd(Z,X)`.

Formalized in `N5Triple.lean` as `exists_coprime_triple`, using
`Int.exists_gcd_one'` and the `gcd_add_mul_right_right` identities.

## Stage 4 (done): radical divisibility

Let `a, b, c` be the natural triple from Stage 2 applied to `Z, X, Y`.
Prove

```
rad (a * b * c) ∣ R'',
R'' = rad (z * x₀ * (x₀ - z)).
```

Since `a, b, c` are the absolute values of `Z, X, Y`, their product is
`|z * x₀ * (x₁+x₂)| / d^3`, and `x₁+x₂ = z - x₀`; the radical divides
`rad (z * x₀ * (x₀ - z))`.

Formalized in `N5Triple.lean` as `rad_abc_dvd_of_coprime_triple`,
`exists_abc_rad_dvd`, and `exists_abc_rad_dvd_coprime` (the last one
also returns `Nat.Coprime a b`, `Nat.Coprime a c`, `Nat.Coprime b c`,
so it is the coprime triple needed by `conditional_triple_bound_rad`;
the `C₀` factor still has to be handled as in Stage 5b).

## Stage 5a (done): coprime triple with radical divisibility

`exists_abc_rad_dvd_coprime` builds `a, b, c` directly from the three
zero-sum branches, so the `Nat.Coprime` facts come from
`Int.isCoprime_iff_nat_coprime` and the radical divisibility from
`rad_natAbs`.  It also returns

```
c = max (max Z.natAbs X.natAbs) Y.natAbs,
```

which gives `H ≤ c * d` once `x = X * d` and `H = x.natAbs`.

## Stage 5b: assembly

Assume the target radical hypothesis `R_bc ≤ C₀ R`; the current Lean
interface uses the stronger `R'' ≤ C₀ R` (with `R''≤rad(z)R_bc`) and
`rad(a*b*c) ∣ R''`.  Let `R'` be an integer upper bound for `C₀ R`.
Stage 4 gives `rad(a*b*c) ∣ R''`, hence `rad(a*b*c) ≤ R'`.  Apply
`conditional_triple_bound_rad` **with `R'`**, not with `R`:

```
log c ≤ exp(C F R').
```

The `C₀` factor is now in `F(R')`; use the comparison

```
F(R') ≤ C₁(C₀) F(R)
```

to get `log c ≤ exp(C' F R)`.  This is exactly the hypothesis of
`conditional_n5_log_compare`.

Then return to `H`:

- `c ≥ H/d` (because `X = x₀/d` and `H = |x₀|` after relabelling);
- `d ≤ |z| ≤ H^{1-η}`, so `log d ≤ (1-η) log H`;
- combine `log H = log(H/d) + log d ≤ log c + (1-η)log H`, hence
  `η log H ≤ log c ≤ exp(C F R)` and `log H ≤ exp(C' F R)`.

This is the Lean version of note 20, **Step 5 only** (the return from
`c` to `H`).  Step 4 (replacing `R'''` by `R` with the `C₀` factor) is
not in `ConditionalN5.lean`.

**Remaining inputs (two analytic + one arithmetic).**

1. The hypothesis `(W)` for `a, b, c` is not yet derived from
   `|z| ≤ H^{1-η}`.  The implication needs
   `exp((log c)^τ sqrt(log_2^* c)) ≤ H^η`, which holds for large `H`
   but not unconditionally; either take `(W)` as an explicit hypothesis
   or add a threshold `H ≥ H_0` and the analytic lemma.
2. The comparison `F(R') ≤ C₁(C₀) F(R)` for the `C₀`-inflated radical
   is proved on paper in note 34, but not in Lean.
   `conditional_n5_log_compare` still takes it as an explicit
   hypothesis.

The remaining analytic input is the `(W)` transfer; the comparison is
proved on paper.  The arithmetic `H ≤ c*d`, `d ≤ H^{1-η}` link is the
third (non-analytic) input.

Three interfaces are formalized in `ConditionalN5.lean`:

- `conditional_n5_of_abc` (simplified):
  ```
  (W) → rad(a*b*c) ≤ R → H ≤ c → log H ≤ exp(C F R);
  ```
- `conditional_n5_log` (full log return):
  ```
  (W) → rad(a*b*c) ≤ R → H ≤ c*d → d ≤ H^{1-η}
      → log H ≤ exp(C' F R).
  ```
- `conditional_n5_log_compare` (explicit comparison):
  ```
  (W) → rad(a*b*c) ≤ R' → F R' ≤ c1 * F R
      → H ≤ c*d → d ≤ H^{1-η} → log H ≤ exp(C' F R).
  ```

`conditional_n5_log` is the actual Step-5 return: from
`H ≤ c*d`, `log H ≤ log c + log d`, `log d ≤ (1-η)log H`, so
`η log H ≤ exp(C F R)`, and the `1/η` factor is absorbed into the
constant using `F(R) ≥ log 2`.

So Stage 5b now consists of deriving, from the five-term data:

1. `(W)` for `a,b,c` from the smallness of `|z|`;
2. `H ≤ c*d` and `d ≤ H^{1-η}` from the max property and `d ≤ |z|`;
3. the **`C₀` comparison**: Stage 4 gives only `rad(a*b*c) ∣ R''`, hence
   `rad(a*b*c) ≤ C₀ R`, not `≤ R`.  Applying
   `conditional_triple_bound_rad` with `R' = C₀ R` gives
   `log c ≤ exp(C F(C₀R))`; to return to `F(R)` one needs
   `F(C₀R) ≤ C₁(C₀) F(R)`.  This is proved on paper in note 34, but
   **not** in `Comparison.lean` (which only has `2 ≤ R' ≤ R`); it
   remains a Lean-formalization gap, not a mathematical one.

## Stage 6: statement

The final theorem should have the form

```
theorem conditional_n5
    (x₀ x₁ x₂ x₃ x₄ : ℤ) (H R : ℕ) {τ : ℝ}
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄)
    (hne : ...)
    (hH : H = maxAbs5 ...)
    (hH0 : H = x₀.natAbs)          -- H attained on I, after relabelling
    (hW : |z| small)
    (hrad : R'' ≤ C₀ * R) :
    ∃ C : ℝ, 0 < C ∧ Real.log H ≤ Real.exp (C * F R)
```

The precise smallness hypothesis (`(W)` for the original `z`, or for the
triple) is a design choice; the cleanest is to state `(W)` for the triple
`a, b, c`, since that is what `conditional_triple_bound_rad` consumes.

**Current Lean interfaces.**  `conditional_n5_of_abc` and
`conditional_n5_log` assume `rad(a*b*c) ≤ R`.  This is the **upper
bound** for the theorem's sharp radical `rad(bc)`; the Lean hypothesis
is stronger and sufficient, but not the sharp form; in particular it
is stronger than the target `R_bc ≤ C₀ R` from notes 19/20.
`conditional_n5_log_compare` closes this gap **logically**: it takes an
explicit `R'` with `rad(a*b*c) ≤ R'` and the comparison hypothesis
`F R' ≤ c1 * F R` for an arbitrary `c1 > 0`, and concludes
`log H ≤ exp(C' F R)`.  The comparison is proved on paper (note 34)
but not formalized; the `(W)` transfer and the arithmetic link
`H ≤ c*d`, `d ≤ H^{1-η}` remain unproved; none is hidden.

## Risk

Stages 2–4 are integer sign/division bookkeeping; no new mathematics.
Stage 5 is the same log absorption already used in `Main.lean`.  But
the remaining gaps are **not** only Lean engineering:

- the `(W)` transfer from `|z| ≤ H^{1-η}` needs a threshold or an
  explicit hypothesis;
- the `C₀` comparison `F(C₀R) ≤ C₁(C₀)F(R)` is proved on paper
  (note 34) but not in Lean;
- the link `H ≤ c*d`, `d ≤ H^{1-η}` from the max data is not proved in
  Lean.

With these three inputs, the conditional `n = 5` theorem would follow;
without them, the Lean interfaces are conditional in a stronger sense
than note 22's Stage 6 target.
