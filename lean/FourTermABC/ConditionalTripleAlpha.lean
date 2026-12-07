module

public import FourTermABC.ConditionalTripleUniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
  ConditionalTripleAlpha.lean

  First step of the general `α` generalization: for `α ≥ 1/2` and
  `D = 1`, the `α`-small-pair hypothesis is stronger than the
  `1/2`-hypothesis, so the uniform triple bound follows from
  `conditional_triple_bound_uniform`.
-/

namespace FourTermABC

/-- Uniform conditional triple bound for `α ≥ 1/2`, `D = 1`. -/
public theorem conditional_triple_bound_uniform_alpha_ge_half
    {τ α : ℝ} (hτ : 0 < τ) (_hα0 : 0 ≤ α) (hα : 1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b c R : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp
        ((Real.log (c : ℝ)) ^ τ *
          (logStar 2 (c : ℝ)) ^ α) →
      rad ((b * c : ℕ) : ℤ) ≤ R →
      Real.log (c : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := conditional_triple_bound_uniform (τ := τ) hτ
  refine ⟨C, hC, ?_⟩
  intro a b c R ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hW hrad
  have hlogStar1 : 1 ≤ logStar 2 (c : ℝ) := one_le_logStar 2 _
  have hsqrt_le : Real.sqrt (logStar 2 (c : ℝ)) ≤
      (logStar 2 (c : ℝ)) ^ α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlogStar1 hα
  have hbase_nonneg : 0 ≤ (Real.log (c : ℝ)) ^ τ :=
    Real.rpow_nonneg (le_of_lt (Real.log_pos (by exact_mod_cast hc1))) _
  have hexp_le : Real.exp
      ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ))) ≤
      Real.exp ((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hsqrt_le hbase_nonneg
  have hden : (c : ℝ) / Real.exp
      ((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α) ≤
      (c : ℝ) / Real.exp
        ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ))) := by
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le
  have hWhalf : (a : ℝ) ≤ (c : ℝ) / Real.exp
      ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ))) :=
    le_trans hW hden
  exact hbound a b c R ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hWhalf hrad

end FourTermABC
