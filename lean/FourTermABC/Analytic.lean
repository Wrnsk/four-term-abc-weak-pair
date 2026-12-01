module

public import FourTermABC.LogStar
public import FourTermABC.Theorem22
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
  Analytic.lean

  The easy part of the analytic chain of note 04: from the weakened-pair
  hypothesis `(W)` to the logarithmic inequality of Step 4, using Theorem
  2.2 (which is taken as an axiom in `Theorem22.lean`).

  The remaining hard part — absorption of `log_3^* c = o(log log c)`,
  monotonicity of `F`, and Corollary 2 — is not formalized here.
-/

namespace FourTermABC

/-- From `a ≤ c / exp E` and `a > 0`, deduce `E ≤ log (c / a)`. -/
public lemma log_ge_of_le_div_exp {a c E : ℝ} (ha : 0 < a)
    (hW : a ≤ c / Real.exp E) : E ≤ Real.log (c / a) := by
  have h_exp_pos : 0 < Real.exp E := Real.exp_pos E
  have hmul : a * Real.exp E ≤ c := by
    have h := mul_le_mul_of_nonneg_right hW (le_of_lt h_exp_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt h_exp_pos)] at h
  have hdiv : Real.exp E ≤ c / a := by
    rw [le_div_iff₀ ha]
    rwa [mul_comm] at hmul
  calc
    E = Real.log (Real.exp E) := (Real.log_exp E).symm
    _ ≤ Real.log (c / a) := Real.log_le_log h_exp_pos hdiv

/-- Step 3 of note 04, before dividing by `log_2^* c`. -/
public lemma step3_log_ge {a c τ : ℝ} (ha : 0 < a)
    (hW : a ≤ c / Real.exp ((Real.log c) ^ τ * Real.sqrt (logStar 2 c))) :
    (Real.log c) ^ τ * Real.sqrt (logStar 2 c) ≤ Real.log (c / a) :=
  log_ge_of_le_div_exp ha hW

/-- Step 3 of note 04, divided by `log_2^* c`. -/
public lemma step3_div {a c τ : ℝ} (ha : 0 < a)
    (hW : a ≤ c / Real.exp ((Real.log c) ^ τ * Real.sqrt (logStar 2 c))) :
    (Real.log c) ^ τ * Real.sqrt (logStar 2 c) / logStar 2 c ≤
      Real.log (c / a) / logStar 2 c := by
  have h := step3_log_ge ha hW
  have hL : 0 < logStar 2 c := logStar_pos 2 c
  gcongr

/-- `E/D ≤ log(c/a)` from `a ≤ c / exp(E/D)`. -/
public lemma log_ge_of_le_div_exp_div {a c E D : ℝ} (ha : 0 < a)
    (hW : a ≤ c / Real.exp (E / D)) : E / D ≤ Real.log (c / a) := by
  have h_exp_pos : 0 < Real.exp (E / D) := Real.exp_pos _
  have hmul : a * Real.exp (E / D) ≤ c := by
    have h := mul_le_mul_of_nonneg_right hW (le_of_lt h_exp_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt h_exp_pos)] at h
  have hdiv : Real.exp (E / D) ≤ c / a := by
    rw [le_div_iff₀ ha]
    rwa [mul_comm] at hmul
  calc
    E / D = Real.log (Real.exp (E / D)) := (Real.log_exp _).symm
    _ ≤ Real.log (c / a) := Real.log_le_log h_exp_pos hdiv

/-- Step 3 with a `D` factor in the exponent denominator. -/
public lemma step3_div_D {a c τ D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hW : a ≤ c / Real.exp (((Real.log c) ^ τ * Real.sqrt (logStar 2 c)) / D)) :
    (Real.log c) ^ τ * Real.sqrt (logStar 2 c) / (D * logStar 2 c) ≤
      Real.log (c / a) / logStar 2 c := by
  have h := log_ge_of_le_div_exp_div (a := a) (c := c)
    (E := (Real.log c) ^ τ * Real.sqrt (logStar 2 c)) (D := D) ha hW
  have hL : 0 < logStar 2 c := logStar_pos 2 c
  have hDne : D ≠ 0 := ne_of_gt hD
  have hLne : logStar 2 c ≠ 0 := ne_of_gt hL
  calc
    (Real.log c) ^ τ * Real.sqrt (logStar 2 c) / (D * logStar 2 c) =
        ((Real.log c) ^ τ * Real.sqrt (logStar 2 c) / D) / logStar 2 c := by
      field_simp [hDne, hLne]
    _ ≤ Real.log (c / a) / logStar 2 c :=
      div_le_div_of_nonneg_right h (le_of_lt hL)

/-- Step 3 combined with Theorem 2.2: the weakened-pair hypothesis and
the abc inequality give the bound `(log c)^τ / sqrt(log_2^* c) ≤
exp(κ · F(R'))`, in the multiplied form
`(log c)^τ · sqrt(log_2^* c) / log_2^* c ≤ exp(...)`. -/
public lemma step3_combined {a b c : ℕ} {τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)))) :
    ∃ κ : ℝ, 0 < κ ∧
      (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
          logStar 2 (c : ℝ) ≤
        Real.exp
          (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
                logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
           Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) := by
  obtain ⟨κ, hκ, h22⟩ := theorem_2_2
  refine ⟨κ, hκ, le_trans ?_ (h22 a b c ha hb hc hcop_ab hcop_ac hcop_bc hab)⟩
  exact step3_div (by exact_mod_cast ha) hW

/-- Step 3 with `κ` fixed externally (for the uniform form of the bound). -/
public lemma step3_combined_with_kappa {a b c : ℕ} {τ : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)))) :
    (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) := by
  exact le_trans (step3_div (by exact_mod_cast ha) hW) h22

/-- Step 3 with `κ` and `D` fixed externally. -/
public lemma step3_combined_with_kappa_D {a b c : ℕ} {τ : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) {D : ℝ} (hD : 0 < D)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) / D)) :
    (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) := by
  exact le_trans (step3_div_D (by exact_mod_cast ha) hD hW) h22

/-- Step 4 from an externally supplied Step-3 inequality. -/
public lemma step4_log_of_step3 {b c : ℕ} {τ κ : ℝ} (hc1 : 1 < c)
    (hstep3 : (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 / 2) * Real.log (logStar 2 (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have hlc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc1)
  have hL : 0 < logStar 2 (c : ℝ) := logStar_pos 2 (c : ℝ)
  have hpow : 0 < (Real.log (c : ℝ)) ^ τ := Real.rpow_pos_of_pos hlc τ
  have hsqrt : 0 < Real.sqrt (logStar 2 (c : ℝ)) := Real.sqrt_pos_of_pos hL
  have hLHS_pos :
      0 < (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        logStar 2 (c : ℝ) :=
    div_pos (mul_pos hpow hsqrt) hL
  have hlog := Real.log_le_log hLHS_pos hstep3
  have hlogLHS :
      Real.log ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
          logStar 2 (c : ℝ)) =
        τ * Real.log (Real.log (c : ℝ)) -
          (1 / 2) * Real.log (logStar 2 (c : ℝ)) := by
    rw [Real.log_div (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hsqrt))
          (ne_of_gt hL)]
    rw [Real.log_mul (ne_of_gt hpow) (ne_of_gt hsqrt)]
    rw [Real.log_rpow hlc τ]
    rw [Real.log_sqrt (le_of_lt hL)]
    ring
  rw [hlogLHS, Real.log_exp] at hlog
  exact hlog

/-- Step 4 with a `D` factor in the denominator: the extra term is `−log D`. -/
public lemma step4_log_of_step3_D {b c : ℕ} {τ κ : ℝ} (hc1 : 1 < c) {D : ℝ}
    (hD : 0 < D)
    (hstep3 : (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 / 2) * Real.log (logStar 2 (c : ℝ)) - Real.log D ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have hlc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc1)
  have hL : 0 < logStar 2 (c : ℝ) := logStar_pos 2 (c : ℝ)
  have hpow : 0 < (Real.log (c : ℝ)) ^ τ := Real.rpow_pos_of_pos hlc τ
  have hsqrt : 0 < Real.sqrt (logStar 2 (c : ℝ)) := Real.sqrt_pos_of_pos hL
  have hLHS_pos : 0 < (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
      (D * logStar 2 (c : ℝ)) :=
    div_pos (mul_pos hpow hsqrt) (mul_pos hD hL)
  have hlog := Real.log_le_log hLHS_pos hstep3
  have hlogLHS :
      Real.log ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
          (D * logStar 2 (c : ℝ))) =
        τ * Real.log (Real.log (c : ℝ)) -
          (1 / 2) * Real.log (logStar 2 (c : ℝ)) - Real.log D := by
    have hEq : (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) /
        (D * logStar 2 (c : ℝ)) =
        ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)) / D) /
          logStar 2 (c : ℝ) := by
      field_simp [ne_of_gt hD, ne_of_gt hL]
    rw [hEq]
    rw [Real.log_div
      (div_ne_zero (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hsqrt)) (ne_of_gt hD))
      (ne_of_gt hL)]
    rw [Real.log_div (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hsqrt)) (ne_of_gt hD)]
    rw [Real.log_mul (ne_of_gt hpow) (ne_of_gt hsqrt)]
    rw [Real.log_rpow hlc τ]
    rw [Real.log_sqrt (le_of_lt hL)]
    ring
  rw [hlogLHS, Real.log_exp] at hlog
  exact hlog

/-- Step 4, logarithmic form: taking logarithms of the Step-3 inequality
gives `τ log log c − (1/2) log log_2^* c ≤ κ · F(R')`. -/
public lemma step4_log {a b c : ℕ} {τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : 1 < c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)))) :
    ∃ κ : ℝ, 0 < κ ∧
      τ * Real.log (Real.log (c : ℝ)) -
          (1 / 2) * Real.log (logStar 2 (c : ℝ)) ≤
        κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  obtain ⟨κ, hκ, hstep3⟩ :=
    step3_combined ha hb hc hcop_ab hcop_ac hcop_bc hab hW
  exact ⟨κ, hκ, step4_log_of_step3 hc1 hstep3⟩

/-- Step 4 with `κ` fixed externally. -/
public lemma step4_log_with_kappa {a b c : ℕ} {τ : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) (hc1 : 1 < c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ)))) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 / 2) * Real.log (logStar 2 (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  exact step4_log_of_step3 hc1 (step3_combined_with_kappa κ h22 ha hW)

/-- Step 4 with `κ` and `D` fixed externally. -/
public lemma step4_log_with_kappa_D {a b c : ℕ} {τ : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) (hc1 : 1 < c) {D : ℝ} (hD : 0 < D)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) / D)) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 / 2) * Real.log (logStar 2 (c : ℝ)) - Real.log D ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  exact step4_log_of_step3_D hc1 hD
    (step3_combined_with_kappa_D κ h22 ha hD hW)

/-- Step 3 with `(log_2^* c)^α` instead of `sqrt(log_2^* c)`. -/
public lemma step3_div_alpha {a c τ α : ℝ} (ha : 0 < a)
    (hW : a ≤ c / Real.exp ((Real.log c) ^ τ * (logStar 2 c) ^ α)) :
    (Real.log c) ^ τ * (logStar 2 c) ^ α / logStar 2 c ≤
      Real.log (c / a) / logStar 2 c := by
  have h := log_ge_of_le_div_exp (a := a) (c := c)
    (E := (Real.log c) ^ τ * (logStar 2 c) ^ α) ha hW
  have hL : 0 < logStar 2 c := logStar_pos 2 c
  exact div_le_div_of_nonneg_right h (le_of_lt hL)

/-- Step 4 with `α`: the logarithmic loss is `(1 - α) log_3^* c`. -/
public lemma step4_log_of_step3_alpha {b c : ℕ} {τ α κ : ℝ} (hc1 : 1 < c)
    (hstep3 : (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 - α) * Real.log (logStar 2 (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have hlc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc1)
  have hL : 0 < logStar 2 (c : ℝ) := logStar_pos 2 (c : ℝ)
  have hpow : 0 < (Real.log (c : ℝ)) ^ τ := Real.rpow_pos_of_pos hlc τ
  have hLα : 0 < (logStar 2 (c : ℝ)) ^ α := Real.rpow_pos_of_pos hL α
  have hLHS_pos : 0 < (Real.log (c : ℝ)) ^ τ *
      (logStar 2 (c : ℝ)) ^ α / logStar 2 (c : ℝ) :=
    div_pos (mul_pos hpow hLα) hL
  have hlog := Real.log_le_log hLHS_pos hstep3
  have hlogLHS :
      Real.log ((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
          logStar 2 (c : ℝ)) =
        τ * Real.log (Real.log (c : ℝ)) -
          (1 - α) * Real.log (logStar 2 (c : ℝ)) := by
    rw [Real.log_div (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hLα)) (ne_of_gt hL)]
    rw [Real.log_mul (ne_of_gt hpow) (ne_of_gt hLα)]
    rw [Real.log_rpow hlc τ]
    rw [Real.log_rpow hL α]
    ring
  rw [hlogLHS, Real.log_exp] at hlog
  exact hlog

/-- Step 3 with `κ` fixed and `α`. -/
public lemma step3_combined_with_kappa_alpha {a b c : ℕ} {τ α : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α)) :
    (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) := by
  exact le_trans (step3_div_alpha (by exact_mod_cast ha) hW) h22

/-- Step 4 with `κ` fixed and `α`. -/
public lemma step4_log_with_kappa_alpha {a b c : ℕ} {τ α : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) (hc1 : 1 < c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α)) :
    τ * Real.log (Real.log (c : ℝ)) -
        (1 - α) * Real.log (logStar 2 (c : ℝ)) ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  exact step4_log_of_step3_alpha hc1
    (step3_combined_with_kappa_alpha κ h22 ha hW)

/-- Step 4 with `α`, extracting `κ` from Theorem 2.2. -/
public lemma step4_log_alpha {a b c : ℕ} {τ α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : 1 < c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α)) :
    ∃ κ : ℝ, 0 < κ ∧
      τ * Real.log (Real.log (c : ℝ)) -
          (1 - α) * Real.log (logStar 2 (c : ℝ)) ≤
        κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  obtain ⟨κ, hκ, h22⟩ := theorem_2_2
  refine ⟨κ, hκ, step4_log_with_kappa_alpha κ ?_ ha hc1 hW⟩
  exact h22 a b c ha hb hc hcop_ab hcop_ac hcop_bc hab

/-- Step 3 with both `α` and `D`. -/
public lemma step3_div_alpha_D {a c τ α D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hW : a ≤ c / Real.exp (((Real.log c) ^ τ *
      (logStar 2 c) ^ α) / D)) :
    (Real.log c) ^ τ * (logStar 2 c) ^ α / (D * logStar 2 c) ≤
      Real.log (c / a) / logStar 2 c := by
  have h := log_ge_of_le_div_exp_div (a := a) (c := c)
    (E := (Real.log c) ^ τ * (logStar 2 c) ^ α) (D := D) ha hW
  have hL : 0 < logStar 2 c := logStar_pos 2 c
  have hDne : D ≠ 0 := ne_of_gt hD
  have hLne : logStar 2 c ≠ 0 := ne_of_gt hL
  calc
    (Real.log c) ^ τ * (logStar 2 c) ^ α / (D * logStar 2 c) =
        ((Real.log c) ^ τ * (logStar 2 c) ^ α / D) / logStar 2 c := by
      field_simp [hDne, hLne]
    _ ≤ Real.log (c / a) / logStar 2 c :=
      div_le_div_of_nonneg_right h (le_of_lt hL)

/-- Step 4 with both `α` and `D`. -/
public lemma step4_log_of_step3_alpha_D {b c : ℕ} {τ α κ : ℝ} (hc1 : 1 < c)
    {D : ℝ} (hD : 0 < D)
    (hstep3 : (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)))) :
    τ * Real.log (Real.log (c : ℝ)) +
        (α - 1) * Real.log (logStar 2 (c : ℝ)) - Real.log D ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  have hlc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc1)
  have hL : 0 < logStar 2 (c : ℝ) := logStar_pos 2 (c : ℝ)
  have hpow : 0 < (Real.log (c : ℝ)) ^ τ := Real.rpow_pos_of_pos hlc τ
  have hLα : 0 < (logStar 2 (c : ℝ)) ^ α := Real.rpow_pos_of_pos hL α
  have hLHS_pos : 0 < (Real.log (c : ℝ)) ^ τ *
      (logStar 2 (c : ℝ)) ^ α / (D * logStar 2 (c : ℝ)) :=
    div_pos (mul_pos hpow hLα) (mul_pos hD hL)
  have hlog := Real.log_le_log hLHS_pos hstep3
  have hlogLHS :
      Real.log ((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
          (D * logStar 2 (c : ℝ))) =
        τ * Real.log (Real.log (c : ℝ)) +
          (α - 1) * Real.log (logStar 2 (c : ℝ)) - Real.log D := by
    have hEq : (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        (D * logStar 2 (c : ℝ)) =
        ((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α / D) /
          logStar 2 (c : ℝ) := by
      field_simp [ne_of_gt hD, ne_of_gt hL]
    rw [hEq]
    rw [Real.log_div
      (div_ne_zero (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hLα)) (ne_of_gt hD))
      (ne_of_gt hL)]
    rw [Real.log_div (mul_ne_zero (ne_of_gt hpow) (ne_of_gt hLα)) (ne_of_gt hD)]
    rw [Real.log_mul (ne_of_gt hpow) (ne_of_gt hLα)]
    rw [Real.log_rpow hlc τ]
    rw [Real.log_rpow hL α]
    ring
  rw [hlogLHS, Real.log_exp] at hlog
  exact hlog

/-- Step 3 with `κ`, `α`, and `D` fixed externally. -/
public lemma step3_combined_with_kappa_alpha_D {a b c : ℕ} {τ α : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) {D : ℝ} (hD : 0 < D)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α) / D)) :
    (Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α /
        (D * logStar 2 (c : ℝ)) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))) := by
  exact le_trans (step3_div_alpha_D (by exact_mod_cast ha) hD hW) h22

/-- Step 4 with `κ`, `α`, and `D` fixed externally. -/
public lemma step4_log_with_kappa_alpha_D {a b c : ℕ} {τ α : ℝ} (κ : ℝ)
    (h22 : Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
      Real.exp
        (κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
              logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
          Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ))))
    (ha : 0 < a) (hc1 : 1 < c) {D : ℝ} (hD : 0 < D)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (((Real.log (c : ℝ)) ^ τ *
        (logStar 2 (c : ℝ)) ^ α) / D)) :
    τ * Real.log (Real.log (c : ℝ)) +
        (α - 1) * Real.log (logStar 2 (c : ℝ)) - Real.log D ≤
      κ * (logStar 3 (((rad ((b * c : ℕ) : ℤ)) : ℝ)) /
            logStar 2 (((rad ((b * c : ℕ) : ℤ)) : ℝ))) *
        Real.log (((rad ((b * c : ℕ) : ℤ)) : ℝ)) := by
  exact step4_log_of_step3_alpha_D hc1 hD
    (step3_combined_with_kappa_alpha_D κ h22 ha hD hW)

end FourTermABC
