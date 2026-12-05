module

public import FourTermABC.N5Triple
public import FourTermABC.LogStar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

/-- For `τ < 1` and `η > 0`, the threshold
`sqrt(log_2^* c) ≤ η (log c)^{1-τ}` holds for all sufficiently large
`c`.  The constant is explicit. -/
public theorem exists_logStar_two_sqrt_threshold
    {η τ : ℝ} (hη : 0 < η) (_hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ c : ℝ, C ≤ c →
      Real.sqrt (logStar 2 c) ≤ η * (Real.log c) ^ (1 - τ) := by
  let δ : ℝ := 1 - τ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let D : ℝ := 1 / (η ^ 2 * δ)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let L0 : ℝ := max (Real.exp 1) (D ^ (1 / δ))
  let C : ℝ := Real.exp L0
  have hC1 : 1 < C := by
    dsimp [C]
    rw [Real.one_lt_exp_iff]
    dsimp [L0]
    exact lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  · intro c hc
    have hcpos : 0 < c := lt_of_lt_of_le (lt_trans zero_lt_one hC1) hc
    have hL0le : L0 ≤ Real.log c := by
      have h := Real.log_le_log (Real.exp_pos L0) hc
      simpa [C, Real.log_exp] using h
    have hLge_e : Real.exp 1 ≤ Real.log c :=
      le_trans (le_max_left _ _) hL0le
    have hLge_D : D ^ (1 / δ) ≤ Real.log c :=
      le_trans (le_max_right _ _) hL0le
    have hLpos : 0 < Real.log c :=
      lt_of_lt_of_le (Real.exp_pos 1) hLge_e
    have hlogL_ge1 : 1 ≤ Real.log (Real.log c) := by
      have h := Real.log_le_log (Real.exp_pos 1) hLge_e
      simpa [Real.log_exp] using h
    have hlogStar : logStar 2 c = Real.log (Real.log c) := by
      rw [logStar_two]
      exact max_eq_left hlogL_ge1
    have hlog_bound : Real.log (Real.log c) ≤
        (Real.log c) ^ δ / δ :=
      Real.log_le_rpow_div hLpos.le hδ
    have hDpow : D ≤ (Real.log c) ^ δ := by
      have h1 : (D ^ (1 / δ)) ^ δ ≤ (Real.log c) ^ δ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hD.le _) hLge_D hδ.le
      have h2 : (D ^ (δ⁻¹)) ^ δ = D :=
        Real.rpow_inv_rpow hD.le hδ.ne'
      have h1' : (D ^ (δ⁻¹)) ^ δ ≤ (Real.log c) ^ δ := by
        simpa [one_div] using h1
      simpa [h2] using h1'
    have hcoef : 1 / δ ≤ η ^ 2 * (Real.log c) ^ δ := by
      have hD' : D = 1 / (η ^ 2 * δ) := rfl
      have hη2 : 0 < η ^ 2 := by positivity
      have hden : 0 < η ^ 2 * δ := mul_pos hη2 hδ
      have h1 : 1 / δ = η ^ 2 * D := by
        rw [hD']
        field_simp [hden.ne', hδ.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hDpow hη2.le
    have hmain : Real.log (Real.log c) ≤
        η ^ 2 * (Real.log c) ^ (2 * δ) := by
      calc
        Real.log (Real.log c) ≤ (Real.log c) ^ δ / δ := hlog_bound
        _ = (1 / δ) * (Real.log c) ^ δ := by ring
        _ ≤ (η ^ 2 * (Real.log c) ^ δ) * (Real.log c) ^ δ :=
              mul_le_mul_of_nonneg_right hcoef
                (Real.rpow_nonneg hLpos.le _)
        _ = η ^ 2 * ((Real.log c) ^ δ * (Real.log c) ^ δ) := by ring
        _ = η ^ 2 * (Real.log c) ^ (δ + δ) := by
              rw [← Real.rpow_add hLpos]
        _ = η ^ 2 * (Real.log c) ^ (2 * δ) := by ring_nf
    have hsq : Real.log (Real.log c) ≤
        (η * (Real.log c) ^ δ) ^ 2 := by
      calc
        Real.log (Real.log c) ≤ η ^ 2 * (Real.log c) ^ (2 * δ) := hmain
        _ = (η * (Real.log c) ^ δ) ^ 2 := by
              rw [show 2 * δ = δ + δ by ring, Real.rpow_add hLpos]
              ring
    have hsqrt := (Real.sqrt_le_left (by positivity :
      (0 : ℝ) ≤ η * (Real.log c) ^ δ)).mpr hsq
    rw [hlogStar]
    exact hsqrt

/-- The exponent appearing in `(W)`. -/
@[expose] public noncomputable def Wexp (τ u : ℝ) : ℝ :=
  (Real.log u) ^ τ * Real.sqrt (logStar 2 u)

/-- The `(W)` scale `u / exp(Wexp τ u)`. -/
@[expose] public noncomputable def Wscale (τ u : ℝ) : ℝ :=
  u / Real.exp (Wexp τ u)

/-- Direct `(W)` transfer from the weak pair condition, with the
correct `g > 1` handling.  The small pair gives
`a ≤ Wscale τ H / g`; `H ≤ c*g` gives `H/g ≤ c`, and monotonicity of
`Wscale τ` plus `Wexp τ (H/g) ≤ Wexp τ H` gives the result. -/
public theorem W_of_small_pair_of_monotone
    {a c g H z : ℕ} {τ C : ℝ}
    (hg : 0 < g) (hHpos : 0 < H) (hHcg : H ≤ c * g)
    (hag : a * g ≤ z)
    (hz : (z : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hE : Wexp τ ((H : ℝ) / (g : ℝ)) ≤ Wexp τ (H : ℝ))
    (hC : C ≤ (H : ℝ) / (g : ℝ))
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C)) :
    (a : ℝ) ≤ (c : ℝ) / Real.exp (Wexp τ (c : ℝ)) := by
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hagR : (a : ℝ) * (g : ℝ) ≤ (z : ℝ) := by exact_mod_cast hag
  have hz' : (z : ℝ) ≤ Wscale τ (H : ℝ) := by
    dsimp [Wscale]
    exact hz
  have ha_le : (a : ℝ) ≤ Wscale τ (H : ℝ) / (g : ℝ) := by
    rw [le_div_iff₀ hgpos]
    calc
      (a : ℝ) * (g : ℝ) ≤ (z : ℝ) := hagR
      _ ≤ Wscale τ (H : ℝ) := hz'
  have hHcgR : (H : ℝ) ≤ (c : ℝ) * (g : ℝ) := by exact_mod_cast hHcg
  have hHdivc : (H : ℝ) / (g : ℝ) ≤ (c : ℝ) := by
    rw [div_le_iff₀ hgpos]
    exact hHcgR
  have hWdiv : Wscale τ (H : ℝ) / (g : ℝ) ≤
      Wscale τ ((H : ℝ) / (g : ℝ)) := by
    have hnum : Wscale τ (H : ℝ) / (g : ℝ) =
        ((H : ℝ) / (g : ℝ)) / Real.exp (Wexp τ (H : ℝ)) := by
      unfold Wscale
      field_simp [hgpos.ne']
    rw [hnum]
    dsimp [Wscale]
    have hexp : Real.exp (Wexp τ ((H : ℝ) / (g : ℝ))) ≤
        Real.exp (Wexp τ (H : ℝ)) := Real.exp_le_exp.mpr hE
    gcongr
  have hmono' : Wscale τ ((H : ℝ) / (g : ℝ)) ≤ Wscale τ (c : ℝ) :=
    hmono (by exact hC) (by exact le_trans hC hHdivc) hHdivc
  calc
    (a : ℝ) ≤ Wscale τ (H : ℝ) / (g : ℝ) := ha_le
    _ ≤ Wscale τ ((H : ℝ) / (g : ℝ)) := hWdiv
    _ ≤ Wscale τ (c : ℝ) := hmono'
    _ = (c : ℝ) / Real.exp (Wexp τ (c : ℝ)) := rfl

/-- Package the derivative criterion for `Wscale`: continuity on `[C,∞)`
and positive derivative on `(C,∞)` imply monotonicity on `[C,∞)`. -/
public theorem Wscale_monotone_of_deriv_pos
    {τ C : ℝ}
    (hcont : ContinuousOn (Wscale τ) (Set.Ici C))
    (hderiv : ∀ u ∈ Set.Ioi C, 0 < deriv (Wscale τ) u) :
    MonotoneOn (Wscale τ) (Set.Ici C) := by
  have hmono : StrictMonoOn (Wscale τ) (Set.Ici C) :=
    strictMonoOn_of_deriv_pos (convex_Ici C) hcont (by
      intro u hu
      rw [interior_Ici] at hu
      exact hderiv u hu)
  exact hmono.monotoneOn

/-- Transfer the weak pair condition through division by `g`:
if `z = Z*g`, `x = X*g`, then the smallness of `z` relative to `x`
implies the smallness of `Z` relative to `X`. -/
public lemma small_after_division
    {z x Z X : ℤ} {g : ℕ} {τ : ℝ}
    (hg : 0 < g)
    (hz : z = Z * (g : ℤ)) (hx : x = X * (g : ℤ))
    (hsmall : (z.natAbs : ℝ) ≤
      (x.natAbs : ℝ) / Real.exp (Wexp τ (x.natAbs : ℝ)))
    (hE : Wexp τ (X.natAbs : ℝ) ≤ Wexp τ (x.natAbs : ℝ)) :
    (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (Wexp τ (X.natAbs : ℝ)) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hzabs : (z.natAbs : ℝ) = (Z.natAbs : ℝ) * (g : ℝ) := by
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
    push_cast
    ring
  have hxabs : (x.natAbs : ℝ) = (X.natAbs : ℝ) * (g : ℝ) := by
    rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
    push_cast
    ring
  have hsmall' : (Z.natAbs : ℝ) * (g : ℝ) ≤
      ((X.natAbs : ℝ) * (g : ℝ)) /
        Real.exp (Wexp τ (x.natAbs : ℝ)) := by
    simpa [hzabs, hxabs] using hsmall
  have hexp : 0 < Real.exp (Wexp τ (x.natAbs : ℝ)) := Real.exp_pos _
  have hdiv : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (Wexp τ (x.natAbs : ℝ)) := by
    rw [le_div_iff₀ hexp] at hsmall' ⊢
    have h' : ((Z.natAbs : ℝ) *
        Real.exp (Wexp τ (x.natAbs : ℝ))) * (g : ℝ) ≤
        (X.natAbs : ℝ) * (g : ℝ) := by
      calc
        ((Z.natAbs : ℝ) * Real.exp (Wexp τ (x.natAbs : ℝ))) * (g : ℝ) =
            ((Z.natAbs : ℝ) * (g : ℝ)) *
              Real.exp (Wexp τ (x.natAbs : ℝ)) := by ring
        _ ≤ (X.natAbs : ℝ) * (g : ℝ) := hsmall'
    exact le_of_mul_le_mul_right h' hgpos
  have hexp_le : Real.exp (Wexp τ (X.natAbs : ℝ)) ≤
      Real.exp (Wexp τ (x.natAbs : ℝ)) := Real.exp_le_exp.mpr hE
  calc
    (Z.natAbs : ℝ) ≤
        (X.natAbs : ℝ) / Real.exp (Wexp τ (x.natAbs : ℝ)) := hdiv
    _ ≤ (X.natAbs : ℝ) / Real.exp (Wexp τ (X.natAbs : ℝ)) := by
      gcongr

/-- Lower bound for the divided term `X`: if `H = X*g` and
`g ≤ H/exp(Wexp τ H)`, then `exp(Wexp τ H) ≤ X`. -/
public lemma exp_Wexp_le_of_g_small
    {X H g : ℕ} {τ : ℝ}
    (hg : 0 < g) (hH : X * g = H)
    (hgsmall : (g : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ))) :
    Real.exp (Wexp τ (H : ℝ)) ≤ (X : ℝ) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hexp : 0 < Real.exp (Wexp τ (H : ℝ)) := Real.exp_pos _
  have hHX : (H : ℝ) = (X : ℝ) * (g : ℝ) := by
    rw [← hH]
    push_cast
    ring
  have h1 : (g : ℝ) * Real.exp (Wexp τ (H : ℝ)) ≤ (H : ℝ) := by
    have h := hgsmall
    rw [le_div_iff₀ hexp] at h
    linarith
  have h2 : Real.exp (Wexp τ (H : ℝ)) ≤ (H : ℝ) / (g : ℝ) := by
    rw [le_div_iff₀ hgpos]
    linarith
  rw [hHX] at h2
  field_simp [hgpos.ne'] at h2
  simpa [← hH] using h2

end FourTermABC
