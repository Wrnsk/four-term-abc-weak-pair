module

public import FourTermABC.Assembly
public import FourTermABC.Analytic
public import FourTermABC.Absorption
import Mathlib.Tactic

set_option maxHeartbeats 1000000

open Filter
open scoped Topology

namespace FourTermABC

public theorem main_bound
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : 2 ≤ maxAbs4 x₁ x₂ x₃ x₄)
    {τ : ℝ} (hτ : 0 < τ)
    (hW : ((x₁ + x₂).natAbs : ℝ) ≤
      ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ) /
        Real.exp ((Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) ^ τ *
          Real.sqrt (logStar 2 (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))))) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)) ≤
        Real.exp (C * (logStar 3 (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ) /
          logStar 2 (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ)) *
          Real.log (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ)) := by
  let H : ℕ := maxAbs4 x₁ x₂ x₃ x₄
  let R : ℕ := rad (x₁ * x₂ * x₃ * x₄)
  have hHle : 2 ≤ H := hH
  have hW_H : ((x₁ + x₂).natAbs : ℝ) ≤
      (H : ℝ) / Real.exp ((Real.log (H : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (H : ℝ))) := hW
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_two hHle)
  have hlogH_pos : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hHle))
  have hsqrt_pos : 0 < Real.sqrt (logStar 2 (H : ℝ)) :=
    Real.sqrt_pos.mpr (logStar_pos 2 (H : ℝ))
  have hexp_gt_one : 1 < Real.exp ((Real.log (H : ℝ)) ^ τ *
      Real.sqrt (logStar 2 (H : ℝ))) := by
    rw [Real.one_lt_exp_iff]
    exact mul_pos (Real.rpow_pos_of_pos hlogH_pos τ) hsqrt_pos
  have hlt : ((x₁ + x₂).natAbs : ℝ) < (H : ℝ) := by
    calc
      ((x₁ + x₂).natAbs : ℝ) ≤
          (H : ℝ) / Real.exp ((Real.log (H : ℝ)) ^ τ *
            Real.sqrt (logStar 2 (H : ℝ))) := hW_H
      _ < (H : ℝ) := div_lt_self hHpos hexp_gt_one
  have hy : (x₁ + x₂).natAbs < H := by exact_mod_cast hlt
  obtain ⟨a, b, c, ha, hb, hc, habc, hcH, hCab, hCac, hCbc, hay, hraddiv⟩ :=
    exists_triple_rad x₁ x₂ x₃ x₄ hsum hcop hne hH hy
  have hc2 : 2 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have hWc : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) := by
    rw [hay, hcH]
    exact hW_H
  obtain ⟨κ, hκ, hstep4⟩ :=
    step4_log ha hb hc hc1 hCab hCac hCbc habc hWc
  obtain ⟨Cδ, hCδ⟩ := exists_logStar_three_le_mul_log_log τ hτ
  have hb1 : 1 ≤ b := by omega
  have hbc2 : 2 ≤ b * c := by
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ b * c := Nat.mul_le_mul hb1 hc2
  have hR'2 : 2 ≤ rad ((b * c : ℕ) : ℤ) := two_le_rad_of_two_le hbc2
  have hraddivR : rad ((b * c : ℕ) : ℤ) ∣ R := by
    change rad ((b * c : ℕ) : ℤ) ∣ rad (x₁ * x₂ * x₃ * x₄)
    exact hraddiv
  have hR'leR : rad ((b * c : ℕ) : ℤ) ≤ R :=
    Nat.le_of_dvd (rad_pos _) hraddivR
  have hR2 : 2 ≤ R := le_trans hR'2 hR'leR
  have hR'2R : (2 : ℝ) ≤ (rad ((b * c : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hR'2
  have hR'leR_R : (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hR'leR
  have hR2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hF_lower : Real.log 2 ≤ F (R : ℝ) := F_lower hR2R
  have hFR_nonneg : 0 ≤ F (R : ℝ) := le_trans (le_of_lt hlog2pos) hF_lower
  have hFcomp : F (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ C1 * F (R : ℝ) :=
    F_comparison hR'2R hR'leR_R
  let Csmall : ℝ := max C0 (max Cδ 2)
  have hC0_le : C0 ≤ Csmall := le_max_left _ _
  have hCδ_le : Cδ ≤ Csmall := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2_le : (2 : ℝ) ≤ Csmall := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCsmall_gt1 : 1 < Csmall := lt_of_lt_of_le one_lt_C0 hC0_le
  have hlogCsmall_gt1 : 1 < Real.log Csmall := one_lt_log_of_C0_le hC0_le
  have hloglogCsmall_pos : 0 < Real.log (Real.log Csmall) :=
    Real.log_pos hlogCsmall_gt1
  have hCbig_pos : 0 < Real.log (Real.log Csmall) / Real.log 2 := by
    positivity
  have hsmall : (c : ℝ) < Csmall →
      Real.log (c : ℝ) ≤
        Real.exp ((Real.log (Real.log Csmall) / Real.log 2) * F (R : ℝ)) := by
    intro hltc
    have hcpos : 0 < (c : ℝ) := by positivity
    have hlogc_le : Real.log (c : ℝ) ≤ Real.log Csmall :=
      Real.log_le_log hcpos (le_of_lt hltc)
    have hlogCsmall_eq : Real.log Csmall =
        Real.exp (Real.log (Real.log Csmall)) :=
      (Real.exp_log (lt_trans zero_lt_one hlogCsmall_gt1)).symm
    have hle : Real.log (Real.log Csmall) ≤
        (Real.log (Real.log Csmall) / Real.log 2) * F (R : ℝ) := by
      calc
        Real.log (Real.log Csmall) =
            (Real.log (Real.log Csmall) / Real.log 2) * Real.log 2 := by
          field_simp [ne_of_gt hlog2pos]
        _ ≤ (Real.log (Real.log Csmall) / Real.log 2) * F (R : ℝ) :=
          mul_le_mul_of_nonneg_left hF_lower (le_of_lt hCbig_pos)
    calc
      Real.log (c : ℝ) ≤ Real.log Csmall := hlogc_le
      _ = Real.exp (Real.log (Real.log Csmall)) := hlogCsmall_eq
      _ ≤ Real.exp ((Real.log (Real.log Csmall) / Real.log 2) * F (R : ℝ)) :=
        Real.exp_le_exp.mpr hle
  have hlarge : Csmall ≤ (c : ℝ) →
      Real.log (c : ℝ) ≤ Real.exp ((2 * κ * C1 / τ) * F (R : ℝ)) := by
    intro hge
    have hc0 : C0 ≤ (c : ℝ) := le_trans hC0_le hge
    have hcδ : Cδ ≤ (c : ℝ) := le_trans hCδ_le hge
    have hc2r : (2 : ℝ) ≤ (c : ℝ) := le_trans h2_le hge
    have hlogc_pos : 0 < Real.log (c : ℝ) := by
      exact Real.log_pos (by exact_mod_cast hc1)
    have hstar_eq : Real.log (logStar 2 (c : ℝ)) = logStar 3 (c : ℝ) :=
      logStar_three_eq_log_of_C0_le hc0
    have hstep4' : τ * Real.log (Real.log (c : ℝ)) -
        (1 / 2) * logStar 3 (c : ℝ) ≤ κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      rw [hstar_eq] at hstep4
      simpa [F_def, mul_assoc] using hstep4
    have habs : logStar 3 (c : ℝ) ≤ τ * Real.log (Real.log (c : ℝ)) :=
      hCδ (c : ℝ) hcδ
    have hineq1 : (τ / 2) * Real.log (Real.log (c : ℝ)) ≤
        κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      nlinarith [hstep4', habs, hτ]
    have hineq2 : Real.log (Real.log (c : ℝ)) ≤
        (2 * κ / τ) * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      have hcoef : (2 * κ / τ) * F (rad ((b * c : ℕ) : ℤ) : ℝ) =
          (2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ)) / τ := by
        field_simp [ne_of_gt hτ]
      rw [hcoef, le_div_iff₀ hτ]
      nlinarith [hineq1, hτ]
    have hineq3 : Real.log (Real.log (c : ℝ)) ≤
        (2 * κ * C1 / τ) * F (R : ℝ) := by
      have hcoef : (2 * κ * C1 / τ) * F (R : ℝ) =
          (2 * κ * C1 * F (R : ℝ)) / τ := by
        field_simp [ne_of_gt hτ]
      rw [hcoef, le_div_iff₀ hτ]
      have h2κ : 0 ≤ 2 * κ := by nlinarith [hκ]
      have h1 : τ * Real.log (Real.log (c : ℝ)) ≤
          2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
        nlinarith [hineq1, hτ]
      have h2 : 2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) ≤
          2 * κ * (C1 * F (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hFcomp h2κ
      have h3 : τ * Real.log (Real.log (c : ℝ)) ≤
          2 * κ * (C1 * F (R : ℝ)) := le_trans h1 h2
      nlinarith [h3]
    exact (Real.log_le_iff_le_exp hlogc_pos).mp hineq3
  have hc2r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hlogc_bound : Real.log (c : ℝ) ≤
      Real.exp (max (2 * κ * C1 / τ)
        (Real.log (Real.log Csmall) / Real.log 2) * F (R : ℝ)) := by
    rcases lt_or_ge (c : ℝ) Csmall with hltc | hge
    · have h := hsmall hltc
      have hmax : Real.log (Real.log Csmall) / Real.log 2 ≤
          max (2 * κ * C1 / τ) (Real.log (Real.log Csmall) / Real.log 2) :=
        le_max_right _ _
      have hle := mul_le_mul_of_nonneg_right hmax hFR_nonneg
      exact le_trans h (Real.exp_le_exp.mpr hle)
    · have h := hlarge hge
      have hmax : 2 * κ * C1 / τ ≤
          max (2 * κ * C1 / τ) (Real.log (Real.log Csmall) / Real.log 2) :=
        le_max_left _ _
      have hle := mul_le_mul_of_nonneg_right hmax hFR_nonneg
      exact le_trans h (Real.exp_le_exp.mpr hle)
  refine ⟨max (2 * κ * C1 / τ)
    (Real.log (Real.log Csmall) / Real.log 2), ?_, ?_⟩
  · have hA : 0 < 2 * κ * C1 / τ := by
      have h2κ : 0 < 2 * κ := by nlinarith [hκ]
      exact div_pos (mul_pos h2κ C1_pos) hτ
    exact lt_of_lt_of_le hA (le_max_left _ _)
  · simpa [F_def, mul_assoc, hcH, R] using hlogc_bound

end FourTermABC
