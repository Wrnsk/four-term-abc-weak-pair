module

public import FourTermABC.Main
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/-!
  ConditionalSingleton.lean

  An abstract triple transfer related to, but not identical with, the
  conditional small-singleton lemma of
  `notes/20_conditional_singleton.md`.

  Given a pairwise coprime triple `a + b = c` with the smallness
  hypothesis `(W)`, and a radical bound `rad (b * c) ≤ R` (or
  `rad (a*b*c) ≤ R`), the same Step-3/Step-4/Step-5 chain as in
  `Main.lean` gives

      log c ≤ exp (C * F R).

  **This is not note 20's `R'' ≤ C R` transfer.**  Note 20 uses the
  power saving `a ≤ c^{1-η}` and its `R''` is a specific ambient
  radical; here `R` is an abstract upper bound and the hypothesis is
  `(W)`.  The relation between the two is discussed in notes 20 and 22.
-/

namespace FourTermABC

/-- Conditional triple bound.  If `a + b = c` is a pairwise coprime
triple satisfying `(W)` and `rad (b * c) ≤ R`, then `log c` is bounded
by `exp (C * F R)`. -/
public theorem conditional_triple_bound
    (a b c R : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hR2 : 2 ≤ R)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : 1 < c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((b * c : ℕ) : ℤ) ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (c : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  have hc2 : 2 ≤ c := by omega
  obtain ⟨κ, hκ, hstep4⟩ :=
    step4_log ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hW
  obtain ⟨Cδ, hCδ⟩ := exists_logStar_three_le_mul_log_log τ hτ
  have hb1 : 1 ≤ b := by omega
  have hbc2 : 2 ≤ b * c := by
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ b * c := Nat.mul_le_mul hb1 hc2
  have hR'2 : 2 ≤ rad ((b * c : ℕ) : ℤ) := two_le_rad_of_two_le hbc2
  have hR'leR : rad ((b * c : ℕ) : ℤ) ≤ R := hrad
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
  · simpa [F_def, mul_assoc] using hlogc_bound

/-- Variant with the abstract radical bound `rad (a * b * c) ≤ R`.
This is **not** literally note 20's `R'' ≤ C R`: `R''` there is a
specific ambient radical, and note 20 uses the power-saving hypothesis
`a ≤ c^{1-η}` rather than `(W)`. -/
public theorem conditional_triple_bound_rad
    (a b c R : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hR2 : 2 ≤ R)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : 1 < c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((a * b * c : ℕ) : ℤ) ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (c : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  have habc_ne : a * b * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)) (ne_of_gt hc)
  have hdvd : b * c ∣ a * b * c := ⟨a, by ring⟩
  have hraddvd : rad ((b * c : ℕ) : ℤ) ∣ rad ((a * b * c : ℕ) : ℤ) :=
    rad_nat_dvd_rad_nat hdvd habc_ne
  have hle : rad ((b * c : ℕ) : ℤ) ≤ rad ((a * b * c : ℕ) : ℤ) :=
    Nat.le_of_dvd (rad_pos _) hraddvd
  exact conditional_triple_bound a b c R hτ hR2 ha hb hc hc1
    hcop_ab hcop_ac hcop_bc hab hW (le_trans hle hrad)

end FourTermABC
