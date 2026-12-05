module

public import FourTermABC.N5W
public import FourTermABC.ConditionalN5

/-!
  ConditionalN5T.lean

  The correct Step-5 return for the **weak pair condition**
  `d ≤ T(H) = H / exp(Wexp τ H)`, as opposed to the stronger
  `d ≤ H^{1-η}` used in `ConditionalN5.lean`.

  From `H ≤ c*d` and `d ≤ H/exp(E(H))` we get `E(H) ≤ log c`; if the
  triple bound gives `log c ≤ exp(C F R)`, then
  `(log H)^τ ≤ exp(C F R)`, hence `log H ≤ exp((C/τ) F R)`.
-/

namespace FourTermABC

/-- Step-5 return from `c` to `H` for the weak pair condition. -/
public theorem conditional_n5_log_T
    {_a _b c H d R : ℕ} {τ C : ℝ}
    (hτ : 0 < τ) (hH : 1 < H) (hc : 0 < c) (hd : 0 < d) (hC : 0 < C)
    (hHcd : H ≤ c * d)
    (hdsmall : (d : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hbound : Real.log (c : ℝ) ≤ Real.exp (C * F (R : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hcpos : (0 : ℝ) < (c : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hHcdR : (H : ℝ) ≤ (c : ℝ) * (d : ℝ) := by exact_mod_cast hHcd
  have hEd_le_logc : Wexp τ (H : ℝ) ≤ Real.log (c : ℝ) := by
    have h1 : (H : ℝ) ≤ (c : ℝ) * ((H : ℝ) / Real.exp (Wexp τ (H : ℝ))) :=
      le_trans hHcdR (mul_le_mul_of_nonneg_left hdsmall (le_of_lt hcpos))
    have hExpPos : 0 < Real.exp (Wexp τ (H : ℝ)) := Real.exp_pos _
    have h1' : (H : ℝ) * Real.exp (Wexp τ (H : ℝ)) ≤ (c : ℝ) * (H : ℝ) := by
      calc
        (H : ℝ) * Real.exp (Wexp τ (H : ℝ)) ≤
            ((c : ℝ) * ((H : ℝ) / Real.exp (Wexp τ (H : ℝ)))) *
              Real.exp (Wexp τ (H : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hExpPos.le
        _ = (c : ℝ) * (H : ℝ) := by
          field_simp [hExpPos.ne']
    have h4 : Real.exp (Wexp τ (H : ℝ)) ≤ (c : ℝ) := by
      nlinarith [h1', hHpos]
    have h5 := Real.log_le_log hExpPos h4
    simpa [Real.log_exp] using h5
  have hE_le : Wexp τ (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) :=
    le_trans hEd_le_logc hbound
  have hsqrt1 : 1 ≤ Real.sqrt (logStar 2 (H : ℝ)) := by
    simp
  have hpow_le : (Real.log (H : ℝ)) ^ τ ≤ Real.exp (C * F (R : ℝ)) := by
    -- `Wexp = (log H)^τ * sqrt(...)`, and the sqrt factor is at least 1.
    have hsplit : (Real.log (H : ℝ)) ^ τ ≤ Wexp τ (H : ℝ) := by
      dsimp [Wexp]
      calc
        (Real.log (H : ℝ)) ^ τ =
            (Real.log (H : ℝ)) ^ τ * 1 := by ring
        _ ≤ (Real.log (H : ℝ)) ^ τ *
            Real.sqrt (logStar 2 (H : ℝ)) := by
              gcongr
    exact le_trans hsplit hE_le
  have hlogpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hroot : Real.log (H : ℝ) ≤
      (Real.exp (C * F (R : ℝ))) ^ (1 / τ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hlogpos.le τ) hpow_le
      (show 0 ≤ 1 / τ by positivity)
    rw [← Real.rpow_mul hlogpos.le τ (1 / τ)] at h1
    have hτne : τ ≠ 0 := hτ.ne'
    have hmul : τ * (1 / τ) = 1 := by field_simp [hτne]
    rw [hmul, Real.rpow_one] at h1
    exact h1
  have hroot_eq : (Real.exp (C * F (R : ℝ))) ^ (1 / τ) =
      Real.exp ((C / τ) * F (R : ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hτ.ne']
  refine ⟨C / τ, div_pos hC hτ, ?_⟩
  rw [hroot_eq] at hroot
  exact hroot

end FourTermABC
