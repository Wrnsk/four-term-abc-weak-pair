# Lean plan: the conditional `n = 5` theorem

The analytic core of note 20 is formalized in
`lean/FourTermABC/ConditionalSingleton.lean`:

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
R'' = rad(z · x₀ · (x₀ - z)).
```

The target is

```
log H ≤ exp(C F R),   assuming R'' ≤ C₀ R.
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
so the result feeds directly into `conditional_triple_bound_rad`).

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

Assume the radical hypothesis `R'' ≤ C₀ R` and the smallness hypothesis
`|z| ≤ H^{1-η}` (or directly `(W)` for the triple).  Apply
`conditional_triple_bound_rad` to get

```
log c ≤ exp(C F R).
```

Then return to `H`:

- `c ≥ H/d` (because `X = x₀/d` and `H = |x₀|` after relabelling);
- `d ≤ |z| ≤ H^{1-η}`, so `log d ≤ (1-η) log H`;
- combine `log H = log(H/d) + log d ≤ log c + (1-η)log H`, hence
  `η log H ≤ log c ≤ exp(C F R)` and `log H ≤ exp(C' F R)`.

This is the Lean version of note 20, Steps 4–5.

**Remaining analytic input.**  The hypothesis `(W)` for `a, b, c` is
not yet derived from `|z| ≤ H^{1-η}`.  The implication
`|z| ≤ H^{1-η} → (W)` needs `exp((log c)^τ sqrt(log_2^* c)) ≤ H^η`,
which holds for large `H` but not unconditionally; the clean Lean
statement should either take `(W)` as an explicit hypothesis or add a
threshold `H ≥ H_0` and the corresponding analytic lemma.  This is the
last missing piece of Stage 5.

Two interfaces are formalized in `ConditionalN5.lean`:

- `conditional_n5_of_abc` (simplified):
  ```
  (W) → rad(a*b*c) ≤ R → H ≤ c → log H ≤ exp(C F R);
  ```
- `conditional_n5_log` (full log return):
  ```
  (W) → rad(a*b*c) ≤ R → H ≤ c*d → d ≤ H^{1-η}
      → log H ≤ exp(C' F R).
  ```

`conditional_n5_log` is the actual Step-5 return: from
`H ≤ c*d`, `log H ≤ log c + log d`, `log d ≤ (1-η)log H`, so
`η log H ≤ exp(C F R)`, and the `1/η` factor is absorbed into the
constant using `F(R) ≥ log 2`.

So Stage 5b now consists only of deriving, from the five-term data:

1. `(W)` for `a,b,c` from the smallness of `|z|`;
2. `H ≤ c*d` and `d ≤ H^{1-η}` from the max property and `d ≤ |z|`.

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

## Risk

Stages 2–4 are integer sign/division bookkeeping; no new mathematics.
Stage 5 is the same absorption already used in `Main.lean`.  The main
risk is Lean proof engineering time, not a mathematical gap.
