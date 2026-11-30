module

public import FourTermABC.Main
public import FourTermABC.Absorption
import Mathlib.Tactic

set_option maxHeartbeats 1000000

open Filter
open scoped Topology

namespace FourTermABC

public lemma logStar_two_eq_log_log_of_C0_le {R : ℝ} (hR : C0 ≤ R) :
    logStar 2 R = Real.log (Real.log R) := by
  have hlogR_ge : Real.exp (Real.exp 1) ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (Real.exp 1))) hR
    simpa [C0_def] using h
  have hloglog_ge : Real.exp 1 ≤ Real.log (Real.log R) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlogR_ge
    simpa using h
  have h1 : 1 ≤ Nat.iterate Real.log 2 R := by
    have hone : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
    have : 1 ≤ Real.log (Real.log R) := le_trans hone hloglog_ge
    simpa [Function.iterate_succ_apply'] using this
  rw [logStar_eq_of_one_le (k := 2) (t := R) h1]
  simp [Function.iterate_succ_apply']

public lemma tendsto_logStar_three_div_logStar_two :
    Tendsto (fun R : ℝ => logStar 3 R / logStar 2 R) atTop (𝓝 0) := by
  have hbase := tendsto_logStar_three_div_log_log
  have heq : (fun R : ℝ => logStar 3 R / Real.log (Real.log R)) =ᶠ[atTop]
      (fun R : ℝ => logStar 3 R / logStar 2 R) := by
    filter_upwards [eventually_ge_atTop C0] with R hR
    rw [logStar_two_eq_log_log_of_C0_le hR]
  exact Tendsto.congr' heq hbase

public lemma exists_ratio_eventually_lt (C ε : ℝ) (_hC : 0 < C) (hε : 0 < ε) :
    ∃ Rε : ℝ, ∀ R ≥ Rε, C * (logStar 3 R / logStar 2 R) ≤ ε := by
  have hlim : Tendsto (fun R : ℝ => C * (logStar 3 R / logStar 2 R)) atTop (𝓝 0) := by
    have h := Filter.Tendsto.const_mul C tendsto_logStar_three_div_logStar_two
    simpa using h
  have hev : ∀ᶠ R : ℝ in atTop, C * (logStar 3 R / logStar 2 R) < ε :=
    (tendsto_order.1 hlim).2 ε hε
  rcases eventually_atTop.1 hev with ⟨Rε, hRε⟩
  exact ⟨Rε, fun R hR => le_of_lt (hRε R hR)⟩

public lemma F_bound_on_Icc {Rε : ℝ} :
    ∃ M : ℝ, 0 < M ∧ ∀ R ∈ Set.Icc (2 : ℝ) Rε, F R ≤ M := by
  refine ⟨max (Real.exp (Real.exp 1)) (F Rε), ?_, ?_⟩
  · exact lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  · intro R hR
    rcases hR with ⟨hR2, hRRε⟩
    by_cases hRC0 : R ≤ C0
    · exact le_trans (F_upper hR2 hRC0) (le_max_left _ _)
    · have hC0R : C0 ≤ R := le_of_lt (lt_of_not_ge hRC0)
      have hC0Rε : C0 ≤ Rε := le_trans hC0R hRRε
      rcases lt_or_eq_of_le hRRε with hlt | heq
      · exact le_trans (le_of_lt (strictMonoOn_F hC0R hC0Rε hlt)) (le_max_right _ _)
      · rw [heq]
        exact le_max_right _ _

public lemma two_le_rad_product {x₁ x₂ x₃ x₄ : ℤ}
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : 2 ≤ maxAbs4 x₁ x₂ x₃ x₄) :
    2 ≤ rad (x₁ * x₂ * x₃ * x₄) := by
  have hprod_ne : x₁ * x₂ * x₃ * x₄ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hne.1 hne.2.1) hne.2.2.1) hne.2.2.2
  have hx1 : x₁ ∣ x₁ * x₂ * x₃ * x₄ := ⟨x₂ * x₃ * x₄, by ring⟩
  have hx2 : x₂ ∣ x₁ * x₂ * x₃ * x₄ := ⟨x₁ * x₃ * x₄, by ring⟩
  have hx3 : x₃ ∣ x₁ * x₂ * x₃ * x₄ := ⟨x₁ * x₂ * x₄, by ring⟩
  have hx4 : x₄ ∣ x₁ * x₂ * x₃ * x₄ := ⟨x₁ * x₂ * x₃, by ring⟩
  have key : ∀ (i : ℤ), maxAbs4 x₁ x₂ x₃ x₄ = i.natAbs →
      i ∣ x₁ * x₂ * x₃ * x₄ → 2 ≤ rad (x₁ * x₂ * x₃ * x₄) := by
    intro i hi hidvd
    have hHdvd : ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℤ) ∣ x₁ * x₂ * x₃ * x₄ := by
      rw [hi]
      exact dvd_trans (Int.natAbs_dvd.mpr (dvd_refl i)) hidvd
    have hrad_dvd : rad ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℤ) ∣
        rad (x₁ * x₂ * x₃ * x₄) := rad_dvd_rad_of_dvd hHdvd hprod_ne
    have h2 : 2 ≤ rad ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℤ) :=
      two_le_rad_of_two_le hH
    exact le_trans h2 (Nat.le_of_dvd (rad_pos _) hrad_dvd)
  rcases maxAbs4_eq x₁ x₂ x₃ x₄ with h | h | h | h
  · exact key x₁ h hx1
  · exact key x₂ h hx2
  · exact key x₃ h hx3
  · exact key x₄ h hx4

public theorem corollary2
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : 2 ≤ maxAbs4 x₁ x₂ x₃ x₄)
    {τ : ℝ} (hτ : 0 < τ)
    (hW : ((x₁ + x₂).natAbs : ℝ) ≤
      ((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ) /
        Real.exp ((Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ))) ^ τ *
          Real.sqrt (logStar 2 (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      Real.log (((maxAbs4 x₁ x₂ x₃ x₄ : ℕ) : ℝ)) ≤
        K * (((rad (x₁ * x₂ * x₃ * x₄) : ℕ) : ℝ) ^ ε) := by
  let H : ℕ := maxAbs4 x₁ x₂ x₃ x₄
  let R : ℕ := rad (x₁ * x₂ * x₃ * x₄)
  obtain ⟨C, hCpos, hstar⟩ := main_bound x₁ x₂ x₃ x₄ hsum hcop hne hH hτ hW
  obtain ⟨Rε0, hRε0⟩ := exists_ratio_eventually_lt C ε hCpos hε
  let Rε : ℝ := max Rε0 2
  have hRε2 : (2 : ℝ) ≤ Rε := le_max_right _ _
  have hRε0_le : Rε0 ≤ Rε := le_max_left _ _
  have hratio : ∀ R' : ℝ, Rε ≤ R' → C * (logStar 3 R' / logStar 2 R') ≤ ε :=
    fun R' hR' => hRε0 R' (le_trans hRε0_le hR')
  obtain ⟨M, hMpos, hM⟩ := F_bound_on_Icc (Rε := Rε)
  refine ⟨Real.exp (C * M), Real.exp_pos _, ?_⟩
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
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
          simpa [H, R, F_def, mul_assoc] using hstar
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
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
          simpa [H, R, F_def, mul_assoc] using hstar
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
