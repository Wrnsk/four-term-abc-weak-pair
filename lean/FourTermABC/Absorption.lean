module

public import FourTermABC.LogStar
import Mathlib.Tactic

/-!
  Absorption.lean

  The absorption step of note 04, Step 4: `log_3^*(c) = o(log log c)`.
  Consequently, for every `τ > 0` there is `C` such that
  `log_3^*(c) ≤ τ · log log c` for all `c ≥ C`.

  This is the first genuinely asymptotic part of the analytic chain.
-/

open Filter Asymptotics
open scoped Topology

namespace FourTermABC

/-- `logStar 3 c / log (log c) → 0` as `c → ∞`. -/
public lemma tendsto_logStar_three_div_log_log :
    Tendsto (fun c : ℝ => logStar 3 c / Real.log (Real.log c))
      atTop (𝓝 0) := by
  have hcomp : (fun c : ℝ => Real.log (Real.log (Real.log c))) =o[atTop]
      (fun c : ℝ => Real.log (Real.log c)) := by
    have h := Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    simpa [Function.comp_def] using h
  have hratio := hcomp.tendsto_div_nhds_zero
  have h3 : Tendsto (fun c : ℝ => Real.log (Real.log (Real.log c))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have heq :
      (fun c : ℝ => Real.log (Real.log (Real.log c)) / Real.log (Real.log c))
        =ᶠ[atTop]
      (fun c : ℝ => logStar 3 c / Real.log (Real.log c)) := by
    filter_upwards [h3.eventually (eventually_ge_atTop (1 : ℝ))] with c hc
    rw [logStar_eq_of_one_le (k := 3) (t := c) hc]
    simp [Function.iterate_succ_apply']
  exact Tendsto.congr' heq hratio

/-- For every `τ > 0`, eventually `log_3^*(c) ≤ τ · log log c`. -/
public lemma exists_logStar_three_le_mul_log_log (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ c ≥ C, logStar 3 c ≤ τ * Real.log (Real.log c) := by
  have hlt : ∀ᶠ c : ℝ in atTop,
      logStar 3 c / Real.log (Real.log c) < τ :=
    (tendsto_order.1 tendsto_logStar_three_div_log_log).2 τ hτ
  have hpos : ∀ᶠ c : ℝ in atTop, 0 < Real.log (Real.log c) := by
    have h2 : Tendsto (fun c : ℝ => Real.log (Real.log c)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    exact h2.eventually (eventually_gt_atTop (0 : ℝ))
  rcases eventually_atTop.1 (hlt.and hpos) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro c hc
  have hlt' := (hC c hc).1
  have hpos' := (hC c hc).2
  rw [← div_mul_cancel₀ (logStar 3 c) (ne_of_gt hpos')]
  exact mul_le_mul_of_nonneg_right (le_of_lt hlt') (le_of_lt hpos')

end FourTermABC
