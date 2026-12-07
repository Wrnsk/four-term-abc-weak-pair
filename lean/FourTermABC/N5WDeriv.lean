module

public import FourTermABC.N5W
public import FourTermABC.Step5
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
  N5WDeriv.lean

  Derivative computation for the `(W)` scale on the range where
  `log_2^*(u) = log (log u)`.  The remaining analytic input is the
  eventual bound `u * Wexp' u < 1`.
-/

namespace FourTermABC

/-- Simplified exponent `(log u)^τ * sqrt(log (log u))`, valid on the
range where `logStar 2 u = log (log u)`. -/
@[expose] public noncomputable def WexpSimple (τ u : ℝ) : ℝ :=
  (Real.log u) ^ τ * Real.sqrt (Real.log (Real.log u))

public lemma Wexp_eq_simple {τ u : ℝ} (hu : C0 ≤ u) :
    Wexp τ u = WexpSimple τ u := by
  have hlog : 1 ≤ Real.log (Real.log u) := by
    have h1 : Real.exp 1 ≤ Real.exp (Real.exp 1) := by
      apply Real.exp_le_exp.mpr
      simp
    have hC0e : Real.exp (Real.exp 1) ≤ C0 := by
      dsimp [C0]
      exact Real.exp_le_exp.mpr h1
    have hlogu : Real.exp 1 ≤ Real.log u := by
      have hlogC0 : Real.log C0 = Real.exp (Real.exp 1) := by
        dsimp [C0]
        rw [Real.log_exp]
      have hC0pos : (0 : ℝ) < C0 := lt_trans zero_lt_one one_lt_C0
      have h := Real.log_le_log hC0pos hu
      rw [hlogC0] at h
      exact le_trans h1 h
    have hlogexp : 1 ≤ Real.log (Real.exp 1) := by
      rw [Real.log_exp]
    exact le_trans hlogexp (Real.log_le_log (Real.exp_pos 1) hlogu)
  unfold Wexp
  rw [logStar_two, max_eq_left hlog]
  rfl

/-- The derivative of `WexpSimple`, as an explicit expression. -/
@[expose] public noncomputable def WexpDeriv (τ u : ℝ) : ℝ :=
  ((Real.log u) ^ (τ - 1) * τ * u⁻¹) *
      Real.sqrt (Real.log (Real.log u)) +
    (Real.log u) ^ τ *
      ((1 / (2 * Real.sqrt (Real.log (Real.log u)))) *
        ((Real.log u)⁻¹ * u⁻¹))

/-- Derivative of `WexpSimple`. -/
public lemma hasDerivAt_WexpSimple {τ u : ℝ} (hu : 0 < u)
    (hL : 0 < Real.log u) (hLL : 0 < Real.log (Real.log u)) :
    HasDerivAt (WexpSimple τ) (WexpDeriv τ u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u :=
    Real.hasDerivAt_log (ne_of_gt hu)
  have hA : HasDerivAt (fun u : ℝ => (Real.log u) ^ τ)
      (((Real.log u) ^ (τ - 1)) * τ * u⁻¹) u := by
    have h := hlog.rpow_const (p := τ) (Or.inl (ne_of_gt hL))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hloglog : HasDerivAt (fun u : ℝ => Real.log (Real.log u))
      ((Real.log u)⁻¹ * u⁻¹) u := by
    have h := (Real.hasDerivAt_log (ne_of_gt hL)).comp u hlog
    simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using h
  have hB : HasDerivAt (fun u : ℝ => Real.sqrt (Real.log (Real.log u)))
      ((1 / (2 * Real.sqrt (Real.log (Real.log u)))) *
        ((Real.log u)⁻¹ * u⁻¹)) u := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hLL)).comp u hloglog
    simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using h
  change HasDerivAt ((fun u : ℝ => (Real.log u) ^ τ) *
    fun u : ℝ => Real.sqrt (Real.log (Real.log u))) _ u
  convert hA.mul hB using 2
  · unfold WexpDeriv
    ring

/-- Derivative of `Wscale` on the range `u > C0`. -/
public lemma hasDerivAt_Wscale {τ u : ℝ} (hu : C0 < u) :
    HasDerivAt (Wscale τ)
      (Real.exp (-Wexp τ u) * (1 - u * WexpDeriv τ u)) u := by
  have hC0le : C0 ≤ u := le_of_lt hu
  have hupos : 0 < u := lt_trans (lt_trans zero_lt_one one_lt_C0) hu
  have hlogu : 1 < Real.log u := one_lt_log_of_C0_le hC0le
  have hL : 0 < Real.log u := lt_trans zero_lt_one hlogu
  have hLL : 0 < Real.log (Real.log u) := Real.log_pos hlogu
  have hE : HasDerivAt (WexpSimple τ) (WexpDeriv τ u) u :=
    hasDerivAt_WexpSimple hupos hL hLL
  have hneg : HasDerivAt (fun v : ℝ => -WexpSimple τ v) (-WexpDeriv τ u) u :=
    hE.neg
  have hexp : HasDerivAt (fun v : ℝ => Real.exp (-WexpSimple τ v))
      (Real.exp (-WexpSimple τ u) * (-WexpDeriv τ u)) u :=
    hneg.exp
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have hprod : HasDerivAt (fun v : ℝ => v * Real.exp (-WexpSimple τ v))
      (Real.exp (-WexpSimple τ u) * (1 - u * WexpDeriv τ u)) u := by
    convert hid.mul hexp using 1
    · ring
  have hEq : Wscale τ =ᶠ[nhds u]
      (fun v : ℝ => v * Real.exp (-WexpSimple τ v)) := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    unfold Wscale
    rw [Wexp_eq_simple (le_of_lt hv), Real.exp_neg, div_eq_mul_inv]
  have hscale := hprod.congr_of_eventuallyEq hEq
  simpa [Wexp_eq_simple hC0le] using hscale

/-- Simplified form of `u * WexpDeriv`. -/
public lemma u_mul_WexpDeriv {τ u : ℝ} (hu : 0 < u)
    (hL : 0 < Real.log u) (hLL : 0 < Real.log (Real.log u)) :
    u * WexpDeriv τ u =
      (Real.log u) ^ (τ - 1) *
        (τ * Real.sqrt (Real.log (Real.log u)) +
          1 / (2 * Real.sqrt (Real.log (Real.log u)))) := by
  have hsqrt : Real.sqrt (Real.log (Real.log u)) ≠ 0 :=
    (Real.sqrt_pos_of_pos hLL).ne'
  have hpow : (Real.log u) ^ (τ - 1) * Real.log u =
      (Real.log u) ^ τ := by
    rw [Real.rpow_sub_one hL.ne' τ]
    field_simp [hL.ne']
  unfold WexpDeriv
  rw [← hpow]
  field_simp [hu.ne', hL.ne', hsqrt]

/-- `Wexp τ` is monotone on `[C0,∞)` for `τ > 0`. -/
public theorem Wexp_monotoneOn {τ : ℝ} (hτ : 0 < τ) :
    MonotoneOn (Wexp τ) (Set.Ici C0) := by
  intro u hu v hv huv
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one
    (le_trans (le_of_lt one_lt_C0) hu)
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one
    (le_trans (le_of_lt one_lt_C0) hv)
  have hlog : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hlogu_pos : 0 < Real.log u :=
    lt_trans zero_lt_one (one_lt_log_of_C0_le hu)
  have hlogu_nonneg : 0 ≤ Real.log u := le_of_lt hlogu_pos
  have hpow : (Real.log u) ^ τ ≤ (Real.log v) ^ τ :=
    Real.rpow_le_rpow hlogu_nonneg hlog hτ.le
  have hloglog : Real.log (Real.log u) ≤ Real.log (Real.log v) :=
    Real.log_le_log hlogu_pos hlog
  have hsqrt : Real.sqrt (Real.log (Real.log u)) ≤
      Real.sqrt (Real.log (Real.log v)) :=
    Real.sqrt_le_sqrt hloglog
  rw [Wexp_eq_simple hu, Wexp_eq_simple hv]
  have hlogv_nonneg : 0 ≤ Real.log v := le_trans hlogu_nonneg hlog
  exact mul_le_mul hpow hsqrt (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hlogv_nonneg τ)

/-- If the scalar bound `u * WexpDeriv τ u ≤ 1/2` holds on `(K,∞)`,
then `Wscale τ` is monotone on `[K,∞)`.  This isolates the remaining
analytic input of note 49. -/
public theorem Wscale_monotoneOn_of_u_mul_deriv_le
    {τ K : ℝ} (hK : C0 < K)
    (hcont : ContinuousOn (Wscale τ) (Set.Ici K))
    (h : ∀ u ∈ Set.Ioi K, u * WexpDeriv τ u ≤ 1 / 2) :
    MonotoneOn (Wscale τ) (Set.Ici K) := by
  refine Wscale_monotone_of_deriv_pos hcont ?_
  intro u hu
  have hKu : K < u := hu
  have hC0u : C0 < u := lt_trans hK hKu
  have hderiv := hasDerivAt_Wscale (τ := τ) hC0u
  have hscalar : u * WexpDeriv τ u ≤ 1 / 2 := h u hu
  have hpos : 0 < Real.exp (-Wexp τ u) * (1 - u * WexpDeriv τ u) := by
    have h1 : 0 < 1 - u * WexpDeriv τ u := by linarith
    positivity
  simpa [hderiv.deriv] using hpos

end FourTermABC
