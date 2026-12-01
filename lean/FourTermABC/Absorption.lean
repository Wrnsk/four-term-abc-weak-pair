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

/-- For `α ≤ 1`, the loss `(1 - α) log_3^* c` is eventually below
`(τ/2) log log c`. -/
public lemma exists_alpha_absorption (τ α : ℝ) (hτ : 0 < τ) (hα : α ≤ 1) :
    ∃ Cδ : ℝ, ∀ c ≥ Cδ,
      (1 - α) * logStar 3 c ≤ (τ / 2) * Real.log (Real.log c) := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · have hA : 0 < 1 - α := by linarith
    obtain ⟨Cδ, hCδ⟩ :=
      exists_logStar_three_le_mul_log_log (τ / (2 * (1 - α))) (by positivity)
    refine ⟨Cδ, fun c hc => ?_⟩
    have h := hCδ c hc
    calc
      (1 - α) * logStar 3 c ≤
          (1 - α) * ((τ / (2 * (1 - α))) * Real.log (Real.log c)) :=
        mul_le_mul_of_nonneg_left h (le_of_lt hA)
      _ = (τ / 2) * Real.log (Real.log c) := by
        field_simp [ne_of_gt hA]
  · subst α
    refine ⟨Real.exp 1, fun c hc => ?_⟩
    have hc1 : 1 ≤ Real.log c := by
      have h := Real.log_le_log (Real.exp_pos 1) hc
      simpa using h
    have hloglog_nonneg : 0 ≤ Real.log (Real.log c) := Real.log_nonneg hc1
    have hτhalf : 0 ≤ τ / 2 := by positivity
    nlinarith

end FourTermABC
