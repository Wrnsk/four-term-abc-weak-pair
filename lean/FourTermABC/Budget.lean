module

public import FourTermABC.Assembly
public import FourTermABC.Analytic
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace FourTermABC

/-- The budget step of note 14: a `D` factor consuming at most `τ - η` of
the `τ log log c` budget leaves `(η/2) log log c ≤ κ F(R')`. -/
public lemma step4_log_budget {b c : ℕ} {τ η κ : ℝ} (hc1 : 1 < c)
    (hc0 : C0 ≤ (c : ℝ)) {D : ℝ} (hD : 0 < D)
    (hbudget : Real.log D ≤ (τ - η) * Real.log (Real.log (c : ℝ)))
    (habs : (1 / 2) * logStar 3 (c : ℝ) ≤
      (η / 2) * Real.log (Real.log (c : ℝ)))
    (hstep3 : (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    (η / 2) * Real.log (Real.log (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have h4 := step4_log_of_step3_D hc1 hD hstep3
  have hstar_eq : Real.log (logStar 2 (c : ℝ)) = logStar 3 (c : ℝ) :=
    logStar_three_eq_log_of_C0_le hc0
  rw [hstar_eq] at h4
  have h1 : η * Real.log (Real.log (c : ℝ)) -
      (1 / 2) * logStar 3 (c : ℝ) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
    linarith [h4, hbudget]
  nlinarith [h1, habs]

/-- Budget step with both `α` and `D`. -/
public lemma step4_log_budget_alpha {b c : ℕ} {τ α η κ : ℝ} (hc1 : 1 < c)
    (hc0 : C0 ≤ (c : ℝ)) {D : ℝ} (hD : 0 < D)
    (hbudget : Real.log D ≤ (τ - η) * Real.log (Real.log (c : ℝ)))
    (habs : (1 - α) * logStar 3 (c : ℝ) ≤
      (η / 2) * Real.log (Real.log (c : ℝ)))
    (hstep3 : (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    (η / 2) * Real.log (Real.log (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have h4 := step4_log_of_step3_alpha_D hc1 hD hstep3
  have hstar_eq : Real.log (logStar 2 (c : ℝ)) = logStar 3 (c : ℝ) :=
    logStar_three_eq_log_of_C0_le hc0
  rw [hstar_eq] at h4
  have h1 : η * Real.log (Real.log (c : ℝ)) -
      (1 - α) * logStar 3 (c : ℝ) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
    linarith [h4, hbudget]
  nlinarith [h1, habs]

end FourTermABC
