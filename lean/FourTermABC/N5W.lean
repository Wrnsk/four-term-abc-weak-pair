module

public import FourTermABC.N5Triple
public import FourTermABC.LogStar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
  N5W.lean

  The analytic bridge from a power saving `a ≤ c^{1-η}` to the `(W)`
  hypothesis used by `ConditionalN5.lean`:

  ```
  a ≤ c / exp((log c)^τ * sqrt(log_2^* c)).
  ```

  The remaining input is the explicit threshold
  `sqrt(log_2^* c) ≤ η * (log c)^(1-τ)`, which holds for large `c`
  when `τ < 1`.
-/

namespace FourTermABC

/-- Power saving implies `(W)` once the iterated logarithm is below
`η (log c)^(1-τ)`. -/
public theorem W_of_power_saving
    {a c : ℕ} {η τ : ℝ}
    (_ha : 0 < a) (hc : 1 < c)
    (_hη : 0 < η) (_hτ : 0 < τ) (_hτ1 : τ < 1)
    (hps : (a : ℝ) ≤ (c : ℝ) ^ (1 - η))
    (hlarge : Real.sqrt (logStar 2 (c : ℝ)) ≤
      η * (Real.log (c : ℝ)) ^ (1 - τ)) :
    (a : ℝ) ≤ (c : ℝ) /
      Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hc)
  have hc1r : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hlogpos : 0 < Real.log (c : ℝ) := Real.log_pos hc1r
  have hτnonneg : 0 ≤ (Real.log (c : ℝ)) ^ τ :=
    Real.rpow_nonneg hlogpos.le τ
  have hE_le : (Real.log (c : ℝ)) ^ τ *
      Real.sqrt (logStar 2 (c : ℝ)) ≤ η * Real.log (c : ℝ) := by
    calc
      (Real.log (c : ℝ)) ^ τ * Real.sqrt (logStar 2 (c : ℝ))
          ≤ (Real.log (c : ℝ)) ^ τ *
              (η * (Real.log (c : ℝ)) ^ (1 - τ)) :=
            mul_le_mul_of_nonneg_left hlarge hτnonneg
      _ = η * ((Real.log (c : ℝ)) ^ (1 - τ) *
              (Real.log (c : ℝ)) ^ τ) := by ring
      _ = η * (Real.log (c : ℝ)) ^ ((1 - τ) + τ) := by
            rw [← Real.rpow_add hlogpos]
      _ = η * Real.log (c : ℝ) := by
            rw [show (1 - τ) + τ = 1 by ring, Real.rpow_one]
  have hps' : (a : ℝ) ≤
      (c : ℝ) / Real.exp (η * Real.log (c : ℝ)) := by
    calc
      (a : ℝ) ≤ (c : ℝ) ^ (1 - η) := hps
      _ = Real.exp ((1 - η) * Real.log (c : ℝ)) := by
            rw [Real.rpow_def_of_pos hcpos]
            congr 1
            ring
      _ = Real.exp (Real.log (c : ℝ) - η * Real.log (c : ℝ)) := by
            congr 1
            ring
      _ = Real.exp (Real.log (c : ℝ)) /
            Real.exp (η * Real.log (c : ℝ)) := by
            rw [Real.exp_sub]
      _ = (c : ℝ) / Real.exp (η * Real.log (c : ℝ)) := by
            rw [Real.exp_log hcpos]
  have hden : Real.exp ((Real.log (c : ℝ)) ^ τ *
      Real.sqrt (logStar 2 (c : ℝ))) ≤
      Real.exp (η * Real.log (c : ℝ)) :=
    Real.exp_le_exp.mpr hE_le
  calc
    (a : ℝ) ≤ (c : ℝ) / Real.exp (η * Real.log (c : ℝ)) := hps'
    _ ≤ (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) := by
          gcongr

/-- From `a*g ≤ z`, `H ≤ c*g`, and `z ≤ H^{1-η}`, get the power
saving `a ≤ c^{1-η}`. -/
public lemma power_saving_of_small_z
    {a c g H z : ℕ} {η : ℝ}
    (hg : 0 < g) (hη0 : 0 < η) (hη1 : η < 1)
    (hag : a * g ≤ z) (hHcg : H ≤ c * g)
    (hz : (z : ℝ) ≤ (H : ℝ) ^ (1 - η)) :
    (a : ℝ) ≤ (c : ℝ) ^ (1 - η) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hηle : 1 - η ≤ 1 := by linarith
  have hgpow : (g : ℝ) ^ (1 - η) ≤ (g : ℝ) := by
    simpa using Real.rpow_le_self_of_one_le hg1 hηle
  have hagR : (a : ℝ) * (g : ℝ) ≤ (z : ℝ) := by exact_mod_cast hag
  have ha_le : (a : ℝ) ≤ (H : ℝ) ^ (1 - η) / (g : ℝ) := by
    rw [le_div_iff₀ hgpos]
    exact le_trans hagR hz
  have hHle : (H : ℝ) ≤ (c : ℝ) * (g : ℝ) := by exact_mod_cast hHcg
  have hHpow_le : (H : ℝ) ^ (1 - η) ≤
      ((c : ℝ) * (g : ℝ)) ^ (1 - η) :=
    Real.rpow_le_rpow (by positivity) hHle (by linarith)
  have hmul : ((c : ℝ) * (g : ℝ)) ^ (1 - η) =
      (c : ℝ) ^ (1 - η) * (g : ℝ) ^ (1 - η) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hHpow_le' : (H : ℝ) ^ (1 - η) ≤
      (c : ℝ) ^ (1 - η) * (g : ℝ) := by
    rw [hmul] at hHpow_le
    exact le_trans hHpow_le
      (mul_le_mul_of_nonneg_left hgpow
        (Real.rpow_nonneg (by positivity) (1 - η)))
  have hHdiv : (H : ℝ) ^ (1 - η) / (g : ℝ) ≤ (c : ℝ) ^ (1 - η) := by
    rw [div_le_iff₀ hgpos]
    exact hHpow_le'
  exact le_trans ha_le hHdiv

end FourTermABC
