module

public import FourTermABC.ConditionalN5
public import FourTermABC.QuadraticComparison

/-!
  ConditionalN5Quadratic.lean

  The `n = 5` conditional theorem with the **quadratic** hypothesis
  H1_2: the theorem radical is bounded by `R' = C R²`, and the
  quadratic comparison of `QuadraticComparison.lean` supplies the
  `F R' ≤ c1 F R` input of `conditional_n5_log_compare`.

  This is an interface wrapper; it does **not** prove H1_2.
-/

namespace FourTermABC

/-- `n = 5` conditional theorem with `R' = C R²` (H1_2). -/
public theorem conditional_n5_log_quadratic
    (a b c H d R R' : ℕ) {τ η C : ℝ}
    (hτ : 0 < τ) (hη0 : 0 < η) (hη1 : η < 1)
    (hC : 1 ≤ C)
    (hR2 : 2 ≤ R) (hR'eq : (R' : ℝ) = C * (R : ℝ) ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hH : 0 < H) (hd : 0 < d)
    (hHcd : H ≤ c * d)
    (hdsmall : (d : ℝ) ≤ (H : ℝ) ^ (1 - η))
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((a * b * c : ℕ) : ℤ) ≤ R') :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  have hR2_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2_real : (2 : ℝ) ≤ (R' : ℝ) := by
    rw [hR'eq]
    nlinarith [hC, hR2_real, sq_nonneg ((R : ℝ) - 1)]
  have hR'2 : 2 ≤ R' := by exact_mod_cast hR'2_real
  have hF : F (R' : ℝ) ≤ C2 C * F (R : ℝ) := by
    rw [hR'eq]
    exact F_quadratic_comparison hC hR2_real
  exact conditional_n5_log_compare a b c H d R R' hτ hη0 hη1 hR2 hR'2
    ha hb hc hH hd hHcd hdsmall hcop_ab hcop_ac hcop_bc hab hW hrad
    (C2 C) (C2_pos hC) hF

end FourTermABC
