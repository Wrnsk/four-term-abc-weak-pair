module

public import FourTermABC.N5WDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
  N5WScalar.lean

  Asymptotic scalar bounds for `Wscale`.  This file proves the eventual
  inequality `u * WexpDeriv τ u ≤ 1/2`, hence monotonicity of
  `Wscale` beyond an explicit noncomputable threshold `WmonoK τ`.
-/

namespace FourTermABC

open Filter Asymptotics
open scoped Topology

/-- `v^(-δ) * log v → 0` for `δ > 0`. -/
public lemma tendsto_rpow_neg_mul_log_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun v : ℝ => v ^ (-δ) * Real.log v) atTop (𝓝 0) := by
  have hlittle : Real.log =o[atTop] fun v : ℝ => v ^ δ :=
    isLittleO_log_rpow_atTop hδ
  have hdiv : Tendsto (fun v : ℝ => Real.log v / v ^ δ) atTop (𝓝 0) :=
    hlittle.tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [Real.rpow_neg (le_of_lt hv) δ, div_eq_mul_inv]
  ring

/-- The full scalar expression tends to zero. -/
public lemma tendsto_scalar_WexpDeriv_zero
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto
      (fun v : ℝ => v ^ (τ - 1) *
        (τ * Real.sqrt (Real.log v) +
          1 / (2 * Real.sqrt (Real.log v))))
      atTop (𝓝 0) := by
  let δ : ℝ := 1 - τ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun v : ℝ => v ^ (-δ) * Real.log v) atTop (𝓝 0) :=
    tendsto_rpow_neg_mul_log_zero hδ
  have hlim2 : Tendsto
      (fun v : ℝ => (τ + 1) * (v ^ (-δ) * Real.log v)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (τ + 1)
  refine squeeze_zero' ?_ ?_ hlim2
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with v hv
    have hvpos : 0 < v := lt_of_lt_of_le (Real.exp_pos 1) hv
    have hlog1 : 1 ≤ Real.log v := by
      have := Real.log_le_log (Real.exp_pos 1) hv
      simpa using this
    have hlogpos : 0 < Real.log v := lt_of_lt_of_le zero_lt_one hlog1
    have hsqrtpos : 0 < Real.sqrt (Real.log v) :=
      Real.sqrt_pos.mpr hlogpos
    positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with v hv
    have hvpos : 0 < v := lt_of_lt_of_le (Real.exp_pos 1) hv
    have hlog1 : 1 ≤ Real.log v := by
      have := Real.log_le_log (Real.exp_pos 1) hv
      simpa using this
    have hlogpos : 0 < Real.log v := lt_of_lt_of_le zero_lt_one hlog1
    have hsqrt1 : 1 ≤ Real.sqrt (Real.log v) :=
      (Real.one_le_sqrt).mpr hlog1
    have hsqrt_le : Real.sqrt (Real.log v) ≤ Real.log v :=
      (Real.sqrt_le_self_iff).mpr (Or.inr hlog1)
    have hinv : 1 / (2 * Real.sqrt (Real.log v)) ≤ 1 / 2 := by
      have h2 : 2 ≤ 2 * Real.sqrt (Real.log v) := by nlinarith
      have hpos : 0 < 2 * Real.sqrt (Real.log v) := by positivity
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2
      simpa using this
    have hbracket : τ * Real.sqrt (Real.log v) +
        1 / (2 * Real.sqrt (Real.log v)) ≤ (τ + 1) * Real.log v := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hτ0.le, hlog1]
    have hpow_nonneg : 0 ≤ v ^ (τ - 1) :=
      Real.rpow_nonneg hvpos.le _
    calc
      v ^ (τ - 1) * (τ * Real.sqrt (Real.log v) +
          1 / (2 * Real.sqrt (Real.log v)))
          ≤ v ^ (τ - 1) * ((τ + 1) * Real.log v) :=
            mul_le_mul_of_nonneg_left hbracket hpow_nonneg
      _ = (τ + 1) * (v ^ (-δ) * Real.log v) := by
        rw [show τ - 1 = -δ by dsimp [δ]; ring]
        ring

/-- `u * WexpDeriv τ u → 0`. -/
public lemma tendsto_u_mul_WexpDeriv_zero
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun u : ℝ => u * WexpDeriv τ u) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun v =>
    v ^ (τ - 1) *
      (τ * Real.sqrt (Real.log v) +
        1 / (2 * Real.sqrt (Real.log v)))
  have hg : Tendsto g atTop (𝓝 0) :=
    tendsto_scalar_WexpDeriv_zero hτ0 hτ1
  have hcomp : Tendsto (fun u : ℝ => g (Real.log u)) atTop (𝓝 0) :=
    hg.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop C0] with u hu
  have huC0 : C0 ≤ u := hu
  have hupos : 0 < u := lt_of_lt_of_le (lt_trans zero_lt_one one_lt_C0) huC0
  have hlogu : 0 < Real.log u :=
    lt_trans zero_lt_one (one_lt_log_of_C0_le huC0)
  have hloglogu : 0 < Real.log (Real.log u) := by
    have h1 : 1 < Real.log u := one_lt_log_of_C0_le huC0
    exact Real.log_pos h1
  have h := u_mul_WexpDeriv (τ := τ) hupos hlogu hloglogu
  simpa [g] using h.symm

/-- Eventually `u * WexpDeriv τ u ≤ 1/2`. -/
public lemma eventually_u_mul_WexpDeriv_le_half
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᶠ u : ℝ in atTop, u * WexpDeriv τ u ≤ 1 / 2 := by
  have ht := tendsto_u_mul_WexpDeriv_zero hτ0 hτ1
  have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Iio.mem_nhds (by norm_num)
  exact (ht.eventually hmem).mono fun u hu => le_of_lt hu

/-- Eventual monotonicity of `Wscale`. -/
public theorem exists_Wscale_monotoneOn
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ K : ℝ, C0 < K ∧ MonotoneOn (Wscale τ) (Set.Ici K) := by
  obtain ⟨K0, hK0⟩ :=
    eventually_atTop.mp (eventually_u_mul_WexpDeriv_le_half hτ0 hτ1)
  let K : ℝ := max K0 (C0 + 1)
  have hK0K : K0 ≤ K := le_max_left _ _
  have hC0K : C0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le (by linarith : C0 < C0 + 1)
      (le_max_right K0 (C0 + 1))
  have hcont : ContinuousOn (Wscale τ) (Set.Ici K) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    exact (hasDerivAt_Wscale (τ := τ) (lt_of_lt_of_le hC0K hu)).differentiableAt.continuousAt
  refine ⟨K, hC0K, Wscale_monotoneOn_of_u_mul_deriv_le hC0K hcont ?_⟩
  intro u hu
  exact hK0 u (le_trans hK0K (le_of_lt hu))

/-- A noncomputable threshold beyond which `Wscale τ` is monotone. -/
public noncomputable def WmonoK (τ : ℝ) : ℝ :=
  if h : 0 < τ ∧ τ < 1 then
    Classical.choose (exists_Wscale_monotoneOn h.1 h.2)
  else C0 + 1

/-- Specification of `WmonoK`. -/
public theorem WmonoK_spec {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    C0 < WmonoK τ ∧ MonotoneOn (Wscale τ) (Set.Ici (WmonoK τ)) := by
  dsimp [WmonoK]
  rw [dite_eq_left ⟨hτ0, hτ1⟩]
  exact Classical.choose_spec (exists_Wscale_monotoneOn hτ0 hτ1)

end FourTermABC
