module

public import FourTermABC.Uniform
public import FourTermABC.ConditionalSingleton

/-!
  ConditionalTripleUniform.lean

  Uniform form of `conditional_triple_bound`: a single constant works
  for all pairwise coprime triples `a+b=c` satisfying `(W)` and
  `rad(bc) ≤ R`.  This is the missing uniform input for the `n=5`
  chain; it is extracted from the `n=4` uniform proof.
-/

namespace FourTermABC

/-- Uniform conditional triple bound with general `α ∈ [0,1]`, `D=1`. -/
public theorem conditional_triple_bound_uniform_alpha
    {τ α : ℝ} (hτ : 0 < τ) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b c R : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α) →
      rad ((b * c : ℕ) : ℤ) ≤ R →
      Real.log (c : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨κ, hκ, h22⟩ := theorem_2_2
  obtain ⟨Cδ, hCδ⟩ := exists_alpha_absorption τ α hτ hα1
  let Csmall : ℝ := max C0 (max Cδ 2)
  let Cfinal : ℝ := max (2 * κ * C1 / τ) (Real.log (Real.log Csmall) / Real.log 2)
  have hC0_le : C0 ≤ Csmall := le_max_left _ _
  have hCδ_le : Cδ ≤ Csmall := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2_le : (2 : ℝ) ≤ Csmall := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCsmall_gt1 : 1 < Csmall := lt_of_lt_of_le one_lt_C0 hC0_le
  have hlogCsmall_gt1 : 1 < Real.log Csmall := one_lt_log_of_C0_le hC0_le
  have hloglogCsmall_pos : 0 < Real.log (Real.log Csmall) :=
    Real.log_pos hlogCsmall_gt1
  have hCbig_pos : 0 < Real.log (Real.log Csmall) / Real.log 2 := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < 2 * κ * C1 / τ := by
    have h2κ : 0 < 2 * κ := by nlinarith [hκ]
    exact div_pos (mul_pos h2κ C1_pos) hτ
  have hCfinal_pos : 0 < Cfinal := lt_of_lt_of_le hA_pos (le_max_left _ _)
  refine ⟨Cfinal, hCfinal_pos, ?_⟩
  intro a b c R ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hW hrad
  have hstep4 : τ * Real.log (Real.log (c : ℝ)) -
      (1 - α) * Real.log (logStar 2 (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) :=
    step4_log_with_kappa_alpha κ
      (h22 a b c ha hb hc hcop_ab hcop_ac hcop_bc hab) ha hc1 hW
  have hb1 : 1 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hbc2 : 2 ≤ b * c := by
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ b * c := Nat.mul_le_mul hb1 hc2
  have hR'2 : 2 ≤ rad ((b * c : ℕ) : ℤ) := two_le_rad_of_two_le hbc2
  have hR'leR : rad ((b * c : ℕ) : ℤ) ≤ R := hrad
  have hR2 : 2 ≤ R := le_trans hR'2 hR'leR
  have hR'2R : (2 : ℝ) ≤ (rad ((b * c : ℕ) : ℤ) : ℝ) := by exact_mod_cast hR'2
  have hR'leR_R : (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR'leR
  have hR2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hF_lower : Real.log 2 ≤ F (R : ℝ) := F_lower hR2R
  have hFR_nonneg : 0 ≤ F (R : ℝ) := le_trans (le_of_lt hlog2pos) hF_lower
  have hFcomp : F (rad ((b * c : ℕ) : ℤ) : ℝ) ≤ C1 * F (R : ℝ) :=
    F_comparison hR'2R hR'leR_R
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
    have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc1)
    have hstar_eq : Real.log (logStar 2 (c : ℝ)) = logStar 3 (c : ℝ) :=
      logStar_three_eq_log_of_C0_le hc0
    have hstep4' : τ * Real.log (Real.log (c : ℝ)) -
        (1 - α) * logStar 3 (c : ℝ) ≤ κ * F (rad ((b * c : ℕ) : ℤ) : ℝ) := by
      rw [hstar_eq] at hstep4
      simpa [F_def, mul_assoc] using hstep4
    have habs : (1 - α) * logStar 3 (c : ℝ) ≤
        (τ / 2) * Real.log (Real.log (c : ℝ)) :=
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
  have hlogc_bound : Real.log (c : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) := by
    rcases lt_or_ge (c : ℝ) Csmall with hltc | hge
    · have h := hsmall hltc
      have hmax : Real.log (Real.log Csmall) / Real.log 2 ≤ Cfinal :=
        le_max_right _ _
      have hle := mul_le_mul_of_nonneg_right hmax hFR_nonneg
      exact le_trans h (Real.exp_le_exp.mpr hle)
    · have h := hlarge hge
      have hmax : 2 * κ * C1 / τ ≤ Cfinal := le_max_left _ _
      have hle := mul_le_mul_of_nonneg_right hmax hFR_nonneg
      exact le_trans h (Real.exp_le_exp.mpr hle)
  exact hlogc_bound

end FourTermABC
