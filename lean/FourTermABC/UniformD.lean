module

public import FourTermABC.Uniform
public import FourTermABC.Budget
import Mathlib.Tactic

set_option maxHeartbeats 3000000

open Filter
open scoped Topology

namespace FourTermABC

/-- Uniform `(★)` with a `D` factor in the exponent denominator, under the
budget condition `log D(u) ≤ (τ - η) log log u`. -/
public theorem main_bound_uniform_D
    {τ : ℝ} (_hτ : 0 < τ)
    {D : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (_hητ : η < τ)
    (hDpos : ∀ u, C0 ≤ u → 0 < D u)
    (hbudget : ∀ u, C0 ≤ u →
      Real.log (D u) ≤ (τ - η) * Real.log (Real.log u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₁ x₂ x₃ x₄ : ℤ),
      x₁ + x₂ + x₃ + x₄ = 0 →
      PairwiseCoprime4 x₁ x₂ x₃ x₄ →
      (x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0) →
      2 ≤ maxAbs4 x₁ x₂ x₃ x₄ →
      ((x₁ + x₂).natAbs : ℝ) ≤
        ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ) /
          Real.exp (((Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) ^ τ *
            Real.sqrt (logStar 2 (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)))) /
              D (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) →
      Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)) ≤
        Real.exp (C * (logStar 3 (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ) /
          logStar 2 (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ)) *
          Real.log (((rad (x₁ * x₂ * x₃ * x₄)) : ℕ) : ℝ)) := by
  obtain ⟨κ, hκ, h22⟩ := theorem_2_2
  obtain ⟨Cδ, hCδ⟩ := exists_logStar_three_le_mul_log_log η hη
  let Csmall : ℝ := max C0 Cδ
  let Cfinal : ℝ := max (2 * κ * C1 / η) (Real.log (Real.log Csmall) / Real.log 2)
  have hC0_le : C0 ≤ Csmall := le_max_left _ _
  have hCδ_le : Cδ ≤ Csmall := le_max_right _ _
  have hCsmall_gt1 : 1 < Csmall := lt_of_lt_of_le one_lt_C0 hC0_le
  have hlogCsmall_gt1 : 1 < Real.log Csmall := one_lt_log_of_C0_le hC0_le
  have hloglogCsmall_pos : 0 < Real.log (Real.log Csmall) :=
    Real.log_pos hlogCsmall_gt1
  have hCbig_pos : 0 < Real.log (Real.log Csmall) / Real.log 2 := by
    positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < 2 * κ * C1 / η := by
    have h2κ : 0 < 2 * κ := by nlinarith [hκ]
    exact div_pos (mul_pos h2κ C1_pos) hη
  have hCfinal_pos : 0 < Cfinal := lt_of_lt_of_le hA_pos (le_max_left _ _)
  refine ⟨Cfinal, hCfinal_pos, ?_⟩
  intro x₁ x₂ x₃ x₄ hsum hcop hne hH hW
  let H : ℕ := maxAbs4 x₁ x₂ x₃ x₄
  let R : ℕ := rad (x₁ * x₂ * x₃ * x₄)
  have hHle : 2 ≤ H := hH
  have hR2 : 2 ≤ R := two_le_rad_product hne hH
  have hR2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hF_lower : Real.log 2 ≤ F (R : ℝ) := F_lower hR2R
  have hFR_nonneg : 0 ≤ F (R : ℝ) := le_trans (le_of_lt hlog2pos) hF_lower
  have hsmallH : (H : ℝ) < Csmall → Real.log (H : ℝ) ≤
      Real.exp (Cfinal * F (R : ℝ)) := by
    intro hlt
    have hHpos : (0 : ℝ) < (H : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two hHle)
    have hlogH_le : Real.log (H : ℝ) ≤ Real.log Csmall :=
      Real.log_le_log hHpos (le_of_lt hlt)
    have hlogCsmall_eq : Real.log Csmall =
        Real.exp (Real.log (Real.log Csmall)) :=
      (Real.exp_log (lt_trans zero_lt_one hlogCsmall_gt1)).symm
    have hle : Real.log (Real.log Csmall) ≤ Cfinal * F (R : ℝ) := by
      have hmax : Real.log (Real.log Csmall) / Real.log 2 ≤ Cfinal :=
        le_max_right _ _
      have h1 : (Real.log (Real.log Csmall) / Real.log 2) * Real.log 2 ≤
          Cfinal * Real.log 2 :=
        mul_le_mul_of_nonneg_right hmax (le_of_lt hlog2pos)
      have h2 : Cfinal * Real.log 2 ≤ Cfinal * F (R : ℝ) :=
        mul_le_mul_of_nonneg_left hF_lower (le_of_lt hCfinal_pos)
      calc
        Real.log (Real.log Csmall) =
            (Real.log (Real.log Csmall) / Real.log 2) * Real.log 2 := by
          field_simp [ne_of_gt hlog2pos]
        _ ≤ Cfinal * Real.log 2 := h1
        _ ≤ Cfinal * F (R : ℝ) := h2
    calc
      Real.log (H : ℝ) ≤ Real.log Csmall := hlogH_le
      _ = Real.exp (Real.log (Real.log Csmall)) := hlogCsmall_eq
      _ ≤ Real.exp (Cfinal * F (R : ℝ)) := Real.exp_le_exp.mpr hle
  by_cases hHsmall : (H : ℝ) < Csmall
  · simpa [H, R, F_def, mul_assoc] using hsmallH hHsmall
  · have hHge : Csmall ≤ (H : ℝ) := le_of_not_gt hHsmall
    have hc0H : C0 ≤ (H : ℝ) := le_trans hC0_le hHge
    have hD_H : 0 < D (H : ℝ) := hDpos (H : ℝ) hc0H
    have hlogH_pos : 0 < Real.log (H : ℝ) :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hHle))
    have hsqrt_pos : 0 < Real.sqrt (logStar 2 (H : ℝ)) :=
      Real.sqrt_pos.mpr (logStar_pos 2 (H : ℝ))
    have hEpos : 0 < ((Real.log (H : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (H : ℝ))) / D (H : ℝ) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hlogH_pos τ) hsqrt_pos) hD_H
    have hexp_gt_one : 1 < Real.exp (((Real.log (H : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (H : ℝ))) / D (H : ℝ)) :=
      Real.one_lt_exp_iff.mpr hEpos
    have hW_H : ((x₁ + x₂).natAbs : ℝ) ≤
        (H : ℝ) / Real.exp (((Real.log (H : ℝ)) ^ τ *
          Real.sqrt (logStar 2 (H : ℝ))) / D (H : ℝ)) := hW
    have hHpos : (0 : ℝ) < (H : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two hHle)
    have hlt : ((x₁ + x₂).natAbs : ℝ) < (H : ℝ) := by
      calc
        ((x₁ + x₂).natAbs : ℝ) ≤
            (H : ℝ) / Real.exp (((Real.log (H : ℝ)) ^ τ *
              Real.sqrt (logStar 2 (H : ℝ))) / D (H : ℝ)) := hW_H
        _ < (H : ℝ) := div_lt_self hHpos hexp_gt_one
    have hy : (x₁ + x₂).natAbs < H := by exact_mod_cast hlt
    obtain ⟨a, b, c, ha, hb, hc, habc, hcH, hCab, hCac, hCbc, hay, hraddiv⟩ :=
      exists_triple_rad x₁ x₂ x₃ x₄ hsum hcop hne hH hy
    have hc0c : C0 ≤ (c : ℝ) := by
      rw [hcH]
      exact hc0H
    have hc2 : 2 ≤ c := by omega
    have hc1 : 1 < c := by omega
    have hDc : 0 < D (c : ℝ) := hDpos (c : ℝ) hc0c
    have hWc : (a : ℝ) ≤
        (c : ℝ) / Real.exp (((Real.log (c : ℝ)) ^ τ *
          Real.sqrt (logStar 2 (c : ℝ))) / D (c : ℝ)) := by
      rw [hay, hcH]
      exact hW_H
    have hcδ : Cδ ≤ (c : ℝ) := by
      have h1 : Cδ ≤ (H : ℝ) := le_trans hCδ_le hHge
      have h2 : (H : ℝ) = (c : ℝ) := by
        rw [hcH]
      linarith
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
    have hR'2R : (2 : ℝ) ≤ (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast hR'2
    have hR'leR_R : (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hR'leR
    have hFcomp : F (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ C1 * F (R : ℝ) :=
      F_comparison hR'2R hR'leR_R
    have hstep3D : (Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ)) / (D (c : ℝ) * logStar 2 (c : ℝ)) ≤
        Real.exp
          (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
                logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
            Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) :=
      step3_combined_with_kappa_D κ
        (h22 a b c ha hb hc hCab hCac hCbc habc) ha hDc hWc
    have hbudget_c : Real.log (D (c : ℝ)) ≤
        (τ - η) * Real.log (Real.log (c : ℝ)) := hbudget (c : ℝ) hc0c
    have habs : (1 / 2) * logStar 3 (c : ℝ) ≤
        (η / 2) * Real.log (Real.log (c : ℝ)) := by
      have h := hCδ (c : ℝ) hcδ
      nlinarith [h, hη]
    have hbase : (η / 2) * Real.log (Real.log (c : ℝ)) ≤
        κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) :=
      step4_log_budget hc1 hc0c hDc hbudget_c habs hstep3D
    have hbaseF : (η / 2) * Real.log (Real.log (c : ℝ)) ≤
        κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      simpa [F_def, mul_assoc] using hbase
    have hlogc_pos : 0 < Real.log (c : ℝ) := by
      exact Real.log_pos (by exact_mod_cast hc1)
    have hineq : Real.log (Real.log (c : ℝ)) ≤
        (2 * κ / η) * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      have hcoef : (2 * κ / η) * F (rad ((b * c : ℕ) : ℤ) : ℝ) =
          (2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ)) / η := by
        field_simp [ne_of_gt hη]
      rw [hcoef, le_div_iff₀ hη]
      calc
        Real.log (Real.log (c : ℝ)) * η =
            2 * ((η / 2) * Real.log (Real.log (c : ℝ))) := by ring
        _ ≤ 2 * (κ * F (rad ((b * c : ℕ) : ℤ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbaseF (by norm_num : (0 : ℝ) ≤ 2)
        _ = 2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by ring
    have hineq3 : Real.log (Real.log (c : ℝ)) ≤
        (2 * κ * C1 / η) * F (R : ℝ) := by
      have hcoef : (2 * κ * C1 / η) * F (R : ℝ) =
          (2 * κ * C1 * F (R : ℝ)) / η := by
        field_simp [ne_of_gt hη]
      rw [hcoef, le_div_iff₀ hη]
      have h2κ : 0 ≤ 2 * κ := by nlinarith [hκ]
      have h1 : η * Real.log (Real.log (c : ℝ)) ≤
          2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
        calc
          η * Real.log (Real.log (c : ℝ)) =
              2 * ((η / 2) * Real.log (Real.log (c : ℝ))) := by ring
          _ ≤ 2 * (κ * F (rad ((b * c : ℕ) : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbaseF (by norm_num : (0 : ℝ) ≤ 2)
          _ = 2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by ring
      have h2 : 2 * κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) ≤
          2 * κ * (C1 * F (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hFcomp h2κ
      have h3 : η * Real.log (Real.log (c : ℝ)) ≤
          2 * κ * (C1 * F (R : ℝ)) := le_trans h1 h2
      nlinarith [h3]
    have hlogc_le : Real.log (c : ℝ) ≤
        Real.exp ((2 * κ * C1 / η) * F (R : ℝ)) :=
      (Real.log_le_iff_le_exp hlogc_pos).mp hineq3
    have hmax : 2 * κ * C1 / η ≤ Cfinal := le_max_left _ _
    have hle := mul_le_mul_of_nonneg_right hmax hFR_nonneg
    have hfinal : Real.log (c : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) :=
      le_trans hlogc_le (Real.exp_le_exp.mpr hle)
    simpa [H, R, F_def, mul_assoc, hcH] using hfinal

/-- Uniform Corollary 2 with a `D` factor in the exponent denominator. -/
public theorem corollary2_uniform_D
    {τ : ℝ} (hτ : 0 < τ)
    {D : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hητ : η < τ)
    (hDpos : ∀ u, C0 ≤ u → 0 < D u)
    (hbudget : ∀ u, C0 ≤ u →
      Real.log (D u) ≤ (τ - η) * Real.log (Real.log u)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (x₁ x₂ x₃ x₄ : ℤ),
      x₁ + x₂ + x₃ + x₄ = 0 →
      PairwiseCoprime4 x₁ x₂ x₃ x₄ →
      (x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0) →
      2 ≤ maxAbs4 x₁ x₂ x₃ x₄ →
      ((x₁ + x₂).natAbs : ℝ) ≤
        ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ) /
          Real.exp (((Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) ^ τ *
            Real.sqrt (logStar 2 (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)))) /
              D (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) →
      Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)) ≤
        K * (((rad (x₁ * x₂ * x₃ * x₄) : ℕ) : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨C, hCpos, hCbound⟩ :=
    main_bound_uniform_D hτ hη hητ hDpos hbudget
  obtain ⟨Rε0, hRε0⟩ := exists_ratio_eventually_lt C ε hCpos hε
  let Rε : ℝ := max Rε0 2
  have hRε2 : (2 : ℝ) ≤ Rε := le_max_right _ _
  have hRε0_le : Rε0 ≤ Rε := le_max_left _ _
  have hratio : ∀ R' : ℝ, Rε ≤ R' → C * (logStar 3 R' / logStar 2 R') ≤ ε :=
    fun R' hR' => hRε0 R' (le_trans hRε0_le hR')
  obtain ⟨M, hMpos, hM⟩ := F_bound_on_Icc (Rε := Rε)
  refine ⟨Real.exp (C * M), Real.exp_pos _, ?_⟩
  intro x₁ x₂ x₃ x₄ hsum hcop hne hH hW
  let H : ℕ := maxAbs4 x₁ x₂ x₃ x₄
  let R : ℕ := rad (x₁ * x₂ * x₃ * x₄)
  have hstar : Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
    simpa [H, R, F_def, mul_assoc] using
      hCbound x₁ x₂ x₃ x₄ hsum hcop hne hH hW
  have hR2 : 2 ≤ R := two_le_rad_product hne hH
  have hR2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR1R : (1 : ℝ) ≤ (R : ℝ) := le_trans (by norm_num) hR2R
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) :=
    Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) hR2R)
  have hKpos : 0 < Real.exp (C * M) := Real.exp_pos _
  have hKge : 1 ≤ Real.exp (C * M) := by
    rw [Real.one_le_exp_iff]
    exact le_of_lt (mul_pos hCpos hMpos)
  have hRpow_ge : 1 ≤ (R : ℝ) ^ ε := Real.one_le_rpow hR1R (le_of_lt hε)
  have hRpow_pos : 0 < (R : ℝ) ^ ε := Real.rpow_pos_of_pos hRpos ε
  by_cases hRge : Rε ≤ (R : ℝ)
  · have hbig : Real.log (H : ℝ) ≤ (R : ℝ) ^ ε := by
      have hF_eq : F (R : ℝ) =
          (logStar 3 (R : ℝ) / logStar 2 (R : ℝ)) * Real.log (R : ℝ) :=
        F_def _
      have hratioR := hratio (R : ℝ) hRge
      have hCF : C * F (R : ℝ) ≤ ε * Real.log (R : ℝ) := by
        rw [hF_eq]
        calc
          C * ((logStar 3 (R : ℝ) / logStar 2 (R : ℝ)) * Real.log (R : ℝ)) =
              (C * (logStar 3 (R : ℝ) / logStar 2 (R : ℝ))) * Real.log (R : ℝ) := by
            ring
          _ ≤ ε * Real.log (R : ℝ) :=
            mul_le_mul_of_nonneg_right hratioR hlogR_nonneg
      calc
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := hstar
        _ ≤ Real.exp (ε * Real.log (R : ℝ)) := Real.exp_le_exp.mpr hCF
        _ = (R : ℝ) ^ ε := by
          rw [Real.rpow_def_of_pos hRpos]
          congr 1
          ring
    have hKmul : (R : ℝ) ^ ε ≤ Real.exp (C * M) * (R : ℝ) ^ ε := by
      calc
        (R : ℝ) ^ ε = 1 * (R : ℝ) ^ ε := (one_mul _).symm
        _ ≤ Real.exp (C * M) * (R : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hKge (le_of_lt hRpow_pos)
    exact le_trans hbig hKmul
  · have hRlt : (R : ℝ) < Rε := lt_of_not_ge hRge
    have hsmall : Real.log (H : ℝ) ≤ Real.exp (C * M) := by
      calc
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := hstar
        _ ≤ Real.exp (C * M) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left
            (hM (R : ℝ) ⟨hR2R, le_of_lt hRlt⟩) (le_of_lt hCpos)
    have hKmul : Real.exp (C * M) ≤ Real.exp (C * M) * (R : ℝ) ^ ε := by
      calc
        Real.exp (C * M) = Real.exp (C * M) * 1 := (mul_one _).symm
        _ ≤ Real.exp (C * M) * (R : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hRpow_ge (le_of_lt hKpos)
    exact le_trans hsmall hKmul

end FourTermABC
