# 10. Lean plan: formalizing the Step-1 reduction

**Status:** implemented in session 3 (`lean/FourTermABC/Reduction.lean`);
this file is kept as the plan/reference. Not a mathematical note.

## Goal

Formalize Step 1 of note 04 in Lean 4 + Mathlib, taking Theorem 2.2 as an
axiom. The target is the combinatorial reduction:

Given `x₁ x₂ x₃ x₄ : ℤ`, pairwise coprime, sum zero,
`H = max |x_i| ≥ 2`, and `|x₁ + x₂| < H`, there exist `a b c : ℕ` with
`0 < a, b, c`, `a + b = c`, `c = H`, pairwise coprime, and
`b * c ∣ |x₁| |x₂| |x₃| |x₄|`, where `a = |x₁ + x₂|`.

This is exactly the part that produces the triple for Theorem 2.2; the
analytic chain (Steps 3–5 of note 04) remains in the note.

## Implementation (session 3)

Done in `lean/FourTermABC/Reduction.lean`:

- `FourTermABC.PairwiseCoprime4`, `FourTermABC.maxAbs4`;
- sign lemma `natAbs_eq_add_of_natAbs_add_lt`;
- `maxAbs4_eq` (the four-way case split), `y_ne_zero`;
- private case lemmas `case_A1`, `case_A2`, `case_B1`, `case_B2`;
- public theorem `FourTermABC.exists_triple`, no `sorry`.

Done in `lean/FourTermABC/Radical.lean`:

- `rad : ℤ → ℕ` via Mathlib's `UniqueFactorizationMonoid.radical`;
- `rad_dvd_rad_of_dvd`, `rad_nat_dvd_rad_nat`, `rad_natAbs`;
- public theorem `FourTermABC.exists_triple_rad`, which additionally gives
  `rad (b * c) ∣ rad (x₁ x₂ x₃ x₄)` — the note's `R' | R`.

`lake build` passes (6671 jobs).  The statement includes `hne` (all four
entries nonzero).  The files use Lean's `module` system; `Basic.lean`,
`Reduction.lean` and `Radical.lean` export their public API with
`public`/`public import`.

## Why not the full Lemma 1

The full lemma needs `log_k^*` and the analytic absorption. Those are
separate projects. The reduction and the radical interface are done; that
is the part where a formal proof can catch sign/case errors.

## Statement sketch

```lean
def PairwiseCoprime4 (x₁ x₂ x₃ x₄ : ℤ) : Prop :=
  IsCoprime x₁ x₂ ∧ IsCoprime x₁ x₃ ∧ IsCoprime x₁ x₄ ∧
  IsCoprime x₂ x₃ ∧ IsCoprime x₂ x₄ ∧ IsCoprime x₃ x₄

theorem exists_triple
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hH : 2 ≤ H) (hy : (x₁ + x₂).natAbs < H) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧ c = H ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      (b = x₂.natAbs ∧ c = x₁.natAbs ∨
       b = x₄.natAbs ∧ c = x₃.natAbs) ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs
```

## Proof outline

1. `y = x₁ + x₂ ≠ 0`: if `y = 0`, then `x₁ = −x₂`; pairwise coprimality
   forces `|x₁| = 1`; similarly `|x₃| = 1`; then `H = 1`, contradiction.
2. Case split on where `H` is attained: `|x₁|`, `|x₂|`, `|x₃|`, `|x₄|`.
3. Case A (`H = |x₁|`, WLOG): `x₁, x₂` have opposite signs, `|x₂| < |x₁|`,
   and `|x₁| = |y| + |x₂|`. Set `(a, b, c) = (|y|, |x₂|, |x₁|)`.
4. Case B (`H = |x₃|`, WLOG): `x₃, x₄` have opposite signs, `|x₄| < |x₃|`,
   and `|x₃| = |y| + |x₄|`. Set `(a, b, c) = (|y|, |x₄|, |x₃|)`.
5. Coprimality: reuse `Basic.lean` lemmas; e.g.
   `gcd(y, x₂) = gcd(x₁, x₂) = 1`, etc.
6. Divisibility: `b * c` is a product of two of the `|x_i|`, so it divides
   the full product.
7. Convert `ℤ`/`natAbs` to `ℕ` and assemble.

## Lean risks

- `Int.natAbs` and absolute-value API: need a lemma for
  `|a + b| < |a|`, `|b| ≤ |a|`, `a + b ≠ 0` ⇒ `|a| = |a + b| + |b|`.
- Sign analysis: case splits on `0 ≤ x_i`; `omega` / `linarith` should
  close the arithmetic goals.
- Pairwise coprime: `IsCoprime` for `ℤ` vs `Nat.Coprime` for `ℕ`;
  convert via `Int.isCoprime_iff_gcd_eq_one` and `Int.natAbs`.
- `b * c ∣ ...`: use `Int.natAbs_mul` and the `Nat` divisibility API.

## Next concrete step

The reduction and the `rad` interface are done.  Options, in order of
value:

1. Define `log_k^*` and formalize the analytic chain (Steps 3–5) with
   Theorem 2.2 as a clearly marked axiom.  This is a real analysis project,
   much larger than the reduction; plan in
   `notes/11_lean_analytic_plan.md`.
2. Stop here: the combinatorial reduction and `R' | R` are the part where
   formalization adds the most value (signs, cases, coprimality,
   divisibility); the analytic part remains in the note.

Do **not** leave a `sorry` in a final commit without marking it in
`lean/README.md`.

## References

- `notes/04_four_term_weakened.md`, Step 1.
- `lean/FourTermABC/Basic.lean`.
- `lean/README.md`.
