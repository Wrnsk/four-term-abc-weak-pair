module

public import FourTermABC.N5WDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
  N5WD.lean

  The `(W)` scale with a general `D` factor:

      E(u) = (log u)^τ (log log u)^α / D(u),
      G(u) = u / exp(E(u)).

  This file only computes the derivative of `G`; monotonicity under a
  slow-variation bound on `D` is the next step.
-/

open Filter Asymptotics
open scoped Topology

namespace FourTermABC

/-- The `(W)` exponent with a `D` factor, on the range where
`log_2^*(u) = log (log u)`. -/
@[expose] public noncomputable def EalphaD (τ α : ℝ) (D : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α * (D u)⁻¹

/-- The corresponding scale. -/
@[expose] public noncomputable def GalphaD (τ α : ℝ) (D : ℝ → ℝ) (u : ℝ) : ℝ :=
  u / Real.exp (EalphaD τ α D u)

/-- Raw derivative of `EalphaD`, with `D'` supplied externally. -/
@[expose] public noncomputable def EalphaDDeriv
    (τ α : ℝ) (D : ℝ → ℝ) (D' u : ℝ) : ℝ :=
  ((((Real.log u) ^ (τ - 1)) * τ * u⁻¹) *
      (Real.log (Real.log u)) ^ α
    + (Real.log u) ^ τ *
      (((Real.log (Real.log u)) ^ (α - 1)) * α *
        ((Real.log u)⁻¹ * u⁻¹))) * (D u)⁻¹
  - ((Real.log u) ^ τ * (Real.log (Real.log u)) ^ α) *
      (D' * (D u ^ 2)⁻¹)

/-- Derivative of `EalphaD`. -/
public lemma hasDerivAt_EalphaD
    {τ α u D' : ℝ} {D : ℝ → ℝ}
    (hD : HasDerivAt D D' u) (hDu : D u ≠ 0)
    (hu : 0 < u) (hL : 0 < Real.log u)
    (hLL : 0 < Real.log (Real.log u)) :
    HasDerivAt (EalphaD τ α D) (EalphaDDeriv τ α D D' u) u := by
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
  have hB : HasDerivAt (fun u : ℝ => (Real.log (Real.log u)) ^ α)
      (((Real.log (Real.log u)) ^ (α - 1)) * α *
        ((Real.log u)⁻¹ * u⁻¹)) u := by
    have h := hloglog.rpow_const (p := α) (Or.inl (ne_of_gt hLL))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hInvD : HasDerivAt (fun u : ℝ => (D u)⁻¹)
      (-(D' * (D u)⁻¹ ^ 2)) u := by
    simpa [Pi.inv_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hD.inv hDu
  have hAB : HasDerivAt
      (fun u : ℝ => (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α)
      ((((Real.log u) ^ (τ - 1)) * τ * u⁻¹) *
          (Real.log (Real.log u)) ^ α
        + (Real.log u) ^ τ *
          (((Real.log (Real.log u)) ^ (α - 1)) * α *
            ((Real.log u)⁻¹ * u⁻¹))) u := hA.mul hB
  have h := hAB.mul hInvD
  convert h using 1
  · funext u
    simp [EalphaD, mul_assoc]
  · simp only [EalphaDDeriv]
    ring_nf

/-- Derivative of `GalphaD`. -/
public lemma hasDerivAt_GalphaD
    {τ α u D' : ℝ} {D : ℝ → ℝ}
    (hD : HasDerivAt D D' u) (hDu : D u ≠ 0)
    (hu : 0 < u) (hL : 0 < Real.log u)
    (hLL : 0 < Real.log (Real.log u)) :
    HasDerivAt (GalphaD τ α D)
      (Real.exp (-EalphaD τ α D u) *
        (1 - u * EalphaDDeriv τ α D D' u)) u := by
  have hE := hasDerivAt_EalphaD (τ := τ) (α := α) hD hDu hu hL hLL
  have hneg : HasDerivAt (fun v : ℝ => -EalphaD τ α D v)
      (-EalphaDDeriv τ α D D' u) u := hE.neg
  have hexp : HasDerivAt (fun v : ℝ => Real.exp (-EalphaD τ α D v))
      (Real.exp (-EalphaD τ α D u) *
        (-EalphaDDeriv τ α D D' u)) u := hneg.exp
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have hprod : HasDerivAt (fun v : ℝ => v * Real.exp (-EalphaD τ α D v))
      (Real.exp (-EalphaD τ α D u) *
        (1 - u * EalphaDDeriv τ α D D' u)) u := by
    convert hid.mul hexp using 1
    · ring
  have hEq : GalphaD τ α D =ᶠ[𝓝 u]
      (fun v : ℝ => v * Real.exp (-EalphaD τ α D v)) := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    unfold GalphaD
    rw [Real.exp_neg, div_eq_mul_inv]
  exact hprod.congr_of_eventuallyEq hEq

/-- Algebraic form of `u * EalphaDDeriv`: factor out `EalphaD`. -/
public lemma u_mul_EalphaDDeriv
    {τ α u D' : ℝ} {D : ℝ → ℝ}
    (hu : u ≠ 0) (hL : Real.log u ≠ 0)
    (hLL : Real.log (Real.log u) ≠ 0) (hDu : D u ≠ 0) :
    u * EalphaDDeriv τ α D D' u =
      EalphaD τ α D u *
        (τ / Real.log u +
          α / (Real.log u * Real.log (Real.log u)) -
          u * D' / D u) := by
  have hpowL : (Real.log u) ^ (τ - 1) * Real.log u = (Real.log u) ^ τ := by
    rw [Real.rpow_sub_one hL τ]
    field_simp [hL]
  have hpowS : (Real.log (Real.log u)) ^ (α - 1) *
      Real.log (Real.log u) = (Real.log (Real.log u)) ^ α := by
    rw [Real.rpow_sub_one hLL α]
    field_simp [hLL]
  unfold EalphaDDeriv EalphaD
  rw [← hpowL, ← hpowS]
  field_simp [hu, hL, hLL, hDu]

/-- `L^(τ-1) (log L)^α → 0`. -/
public lemma tendsto_rpow_sub_one_mul_log_rpow_zero
    {τ α : ℝ} (hτ : τ < 1) (_hα0 : 0 ≤ α) :
    Tendsto (fun u : ℝ =>
      (Real.log u) ^ (τ - 1) * (Real.log (Real.log u)) ^ α)
      atTop (𝓝 0) := by
  have hδ : 0 < 1 - τ := by linarith
  have hlittle : (fun L : ℝ => (Real.log L) ^ α) =o[atTop]
      fun L : ℝ => L ^ (1 - τ) :=
    isLittleO_log_rpow_rpow_atTop α hδ
  have hdiv : Tendsto (fun L : ℝ =>
      (Real.log L) ^ α / L ^ (1 - τ)) atTop (𝓝 0) :=
    hlittle.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun u : ℝ =>
      (Real.log (Real.log u)) ^ α / (Real.log u) ^ (1 - τ))
      atTop (𝓝 0) := hdiv.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  have hpow : (Real.log u) ^ (τ - 1) =
      ((Real.log u) ^ (1 - τ))⁻¹ := by
    rw [show τ - 1 = -(1 - τ) by ring]
    exact Real.rpow_neg (le_of_lt (Real.log_pos hu)) (1 - τ)
  rw [hpow, div_eq_mul_inv]
  ring

/-- `L^(τ-1) (log L)^(α-1) → 0` for `α ≤ 1`. -/
public lemma tendsto_rpow_sub_one_mul_log_rpow_sub_one_zero
    {τ α : ℝ} (hτ : τ < 1) (hα1 : α ≤ 1) :
    Tendsto (fun u : ℝ =>
      (Real.log u) ^ (τ - 1) * (Real.log (Real.log u)) ^ (α - 1))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ => (Real.log u) ^ (τ - 1))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - τ)).comp
      Real.tendsto_log_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    change (Real.log u) ^ (-(1 - τ)) = (Real.log u) ^ (τ - 1)
    congr 1
    ring
  have hS_ev : ∀ᶠ u : ℝ in atTop, 1 ≤ Real.log (Real.log u) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  refine squeeze_zero' ?_ ?_ hbase
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hS_ev] with u hu hS1
    have hLpos : 0 < Real.log u := Real.log_pos hu
    have hSpos : 0 < Real.log (Real.log u) := lt_of_lt_of_le zero_lt_one hS1
    have hpow : 0 ≤ (Real.log (Real.log u)) ^ (α - 1) :=
      Real.rpow_nonneg hSpos.le _
    have hLpow : 0 ≤ (Real.log u) ^ (τ - 1) :=
      Real.rpow_nonneg hLpos.le _
    exact mul_nonneg hLpow hpow
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hS_ev] with u hu hS1
    have hLpos : 0 < Real.log u := Real.log_pos hu
    have hSpos : 0 < Real.log (Real.log u) := lt_of_lt_of_le zero_lt_one hS1
    have hpow_le : (Real.log (Real.log u)) ^ (α - 1) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hS1
        (show α - 1 ≤ 0 by linarith)
      simpa using h
    have hLpow : 0 ≤ (Real.log u) ^ (τ - 1) :=
      Real.rpow_nonneg hLpos.le _
    calc
      (Real.log u) ^ (τ - 1) * (Real.log (Real.log u)) ^ (α - 1)
          ≤ (Real.log u) ^ (τ - 1) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le hLpow
      _ = (Real.log u) ^ (τ - 1) := by ring

/-- Pointwise upper bound for `u * EalphaDDeriv` under `D ≥ 1` and a
slow-variation bound. -/
public lemma u_mul_EalphaDDeriv_le
    {τ α u D' C_D : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hα0 : 0 ≤ α) (hC_D : 0 ≤ C_D) (hCτ : C_D < τ)
    (hu : 1 < u) (hL1 : 1 < Real.log u) (hD1 : 1 ≤ D u)
    (hslow : |u * D' / D u| ≤ C_D / Real.log u) :
    u * EalphaDDeriv τ α D D' u ≤
      (τ + C_D) * (Real.log u) ^ (τ - 1) *
          (Real.log (Real.log u)) ^ α
        + α * (Real.log u) ^ (τ - 1) *
          (Real.log (Real.log u)) ^ (α - 1) := by
  have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
  have hLpos : 0 < Real.log u := lt_trans zero_lt_one hL1
  have hSpos : 0 < Real.log (Real.log u) := Real.log_pos hL1
  have hDu : D u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hD1)
  rw [u_mul_EalphaDDeriv hu0 hLpos.ne' hSpos.ne' hDu]
  have hA_nonneg : 0 ≤ (Real.log u) ^ τ :=
    Real.rpow_nonneg hLpos.le _
  have hB_nonneg : 0 ≤ (Real.log (Real.log u)) ^ α :=
    Real.rpow_nonneg hSpos.le _
  have hAB_nonneg : 0 ≤ (Real.log u) ^ τ *
      (Real.log (Real.log u)) ^ α := mul_nonneg hA_nonneg hB_nonneg
  have hE_le : EalphaD τ α D u ≤
      (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α := by
    unfold EalphaD
    calc
      (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α * (D u)⁻¹
          ≤ (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α * 1 :=
            mul_le_mul_of_nonneg_left
              (inv_le_one_of_one_le₀ hD1) hAB_nonneg
      _ = (Real.log u) ^ τ * (Real.log (Real.log u)) ^ α := by ring
  have hbracket : τ / Real.log u +
      α / (Real.log u * Real.log (Real.log u)) - u * D' / D u
      ≤ τ / Real.log u +
        α / (Real.log u * Real.log (Real.log u)) + C_D / Real.log u := by
    have hneg : -(u * D' / D u) ≤ C_D / Real.log u := by
      calc
        -(u * D' / D u) ≤ |u * D' / D u| := neg_le_abs _
        _ ≤ C_D / Real.log u := hslow
    linarith
  have hupper : u * D' / D u ≤ C_D / Real.log u :=
    le_trans (le_abs_self _) hslow
  have hbracket_nonneg : 0 ≤ τ / Real.log u +
      α / (Real.log u * Real.log (Real.log u)) - u * D' / D u := by
    have hdiff : (τ - C_D) / Real.log u ≤
        τ / Real.log u - u * D' / D u := by
      have h : τ / Real.log u - C_D / Real.log u =
          (τ - C_D) / Real.log u := by ring
      linarith
    have hpos : 0 < (τ - C_D) / Real.log u :=
      div_pos (by linarith) hLpos
    have halpha : 0 ≤ α / (Real.log u * Real.log (Real.log u)) :=
      div_nonneg hα0 (mul_pos hLpos hSpos).le
    linarith
  have hbound_nonneg : 0 ≤ τ / Real.log u +
      α / (Real.log u * Real.log (Real.log u)) + C_D / Real.log u := by
    have h1 : 0 ≤ τ / Real.log u := div_nonneg hτ0.le hLpos.le
    have h2 : 0 ≤ α / (Real.log u * Real.log (Real.log u)) :=
      div_nonneg hα0 (mul_pos hLpos hSpos).le
    have h3 : 0 ≤ C_D / Real.log u := div_nonneg hC_D hLpos.le
    linarith
  have hmain : EalphaD τ α D u *
      (τ / Real.log u +
        α / (Real.log u * Real.log (Real.log u)) - u * D' / D u)
      ≤ ((Real.log u) ^ τ * (Real.log (Real.log u)) ^ α) *
        (τ / Real.log u +
          α / (Real.log u * Real.log (Real.log u)) + C_D / Real.log u) := by
    calc
      EalphaD τ α D u *
          (τ / Real.log u +
            α / (Real.log u * Real.log (Real.log u)) - u * D' / D u)
          ≤ ((Real.log u) ^ τ * (Real.log (Real.log u)) ^ α) *
            (τ / Real.log u +
              α / (Real.log u * Real.log (Real.log u)) - u * D' / D u) :=
            mul_le_mul_of_nonneg_right hE_le hbracket_nonneg
      _ ≤ ((Real.log u) ^ τ * (Real.log (Real.log u)) ^ α) *
          (τ / Real.log u +
            α / (Real.log u * Real.log (Real.log u)) + C_D / Real.log u) :=
            mul_le_mul_of_nonneg_left hbracket
              (mul_nonneg hA_nonneg hB_nonneg)
  refine le_trans hmain ?_
  have hLsub : (Real.log u) ^ τ / Real.log u =
      (Real.log u) ^ (τ - 1) :=
    (Real.rpow_sub_one hLpos.ne' τ).symm
  have hSsub : (Real.log (Real.log u)) ^ α / Real.log (Real.log u) =
      (Real.log (Real.log u)) ^ (α - 1) :=
    (Real.rpow_sub_one hSpos.ne' α).symm
  have hdist :
      ((Real.log u) ^ τ * (Real.log (Real.log u)) ^ α) *
        (τ / Real.log u +
          α / (Real.log u * Real.log (Real.log u)) + C_D / Real.log u)
      = (τ + C_D) * ((Real.log u) ^ τ / Real.log u) *
          (Real.log (Real.log u)) ^ α
        + α * ((Real.log u) ^ τ / Real.log u) *
          ((Real.log (Real.log u)) ^ α / Real.log (Real.log u)) := by
    field_simp [hLpos.ne', hSpos.ne']
    ring
  rw [hdist, hLsub, hSsub]

/-- Eventually `u * EalphaDDeriv ≤ 1/2` under `D ≥ 1` and slow
variation with `C_D < τ`. -/
public theorem eventually_u_mul_EalphaDDeriv_le_half
    {τ α C_D : ℝ} {D D' : ℝ → ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hC_D : 0 ≤ C_D) (hCτ : C_D < τ)
    (hD1 : ∀ᶠ u : ℝ in atTop, 1 ≤ D u)
    (hslow : ∀ᶠ u : ℝ in atTop,
      |u * D' u / D u| ≤ C_D / Real.log u) :
    ∀ᶠ u : ℝ in atTop,
      u * EalphaDDeriv τ α D (D' u) u ≤ 1 / 2 := by
  have hA := tendsto_rpow_sub_one_mul_log_rpow_zero
    (τ := τ) (α := α) hτ1 hα0
  have hB := tendsto_rpow_sub_one_mul_log_rpow_sub_one_zero
    (τ := τ) (α := α) hτ1 hα1
  have hsum : Tendsto (fun u : ℝ =>
      (τ + C_D) * ((Real.log u) ^ (τ - 1) *
        (Real.log (Real.log u)) ^ α)
      + α * ((Real.log u) ^ (τ - 1) *
        (Real.log (Real.log u)) ^ (α - 1)))
      atTop (𝓝 0) := by
    simpa using (hA.const_mul (τ + C_D)).add (hB.const_mul α)
  have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Iio.mem_nhds (by norm_num)
  have hev := hsum.eventually hmem
  filter_upwards [hD1, hslow, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hev] with u hD1u hslowu hu hL1 hsmall
  have hsmall' : (τ + C_D) * (Real.log u) ^ (τ - 1) *
        (Real.log (Real.log u)) ^ α
      + α * (Real.log u) ^ (τ - 1) *
        (Real.log (Real.log u)) ^ (α - 1) < 1 / 2 := by
    simpa [mul_assoc] using hsmall
  exact le_trans
    (u_mul_EalphaDDeriv_le (τ := τ) (α := α) (C_D := C_D)
      hτ0 hα0 hC_D hCτ hu hL1 hD1u hslowu)
    (le_of_lt hsmall')

/-- On `[C0,∞)`, `log_2^* = log log`. -/
public lemma logStar_two_eq_log_log_of_C0_le {c : ℝ} (hc : C0 ≤ c) :
    logStar 2 c = Real.log (Real.log c) := by
  have hcpos : 0 < C0 := lt_trans zero_lt_one one_lt_C0
  have h1 : Real.exp (Real.exp 1) ≤ Real.log c := by
    have h := Real.log_le_log hcpos hc
    simpa [C0, Real.log_exp] using h
  have h2 : Real.exp 1 ≤ Real.log (Real.log c) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) h1
    simpa [Real.log_exp] using h
  have h3 : 1 ≤ Real.log (Real.log c) :=
    le_trans (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))) h2
  rw [logStar_eq_of_one_le (k := 2) (t := c) h3]
  norm_num [Function.iterate_succ, Function.comp_def]

/-- Lower bound for `EalphaD` from the `D` budget. -/
public lemma rpow_eta_le_EalphaD
    {τ α η L S D : ℝ} (hLpos : 0 < L) (hη0 : 0 < η)
    (hα0 : 0 ≤ α) (hS1 : 1 ≤ S)
    (hDpos : 0 < D) (hDle : D ≤ L ^ (τ - η)) :
    L ^ η ≤ L ^ τ * S ^ α * D⁻¹ := by
  have hBpos : 0 < L ^ (τ - η) := Real.rpow_pos_of_pos hLpos _
  have hDinv : (L ^ (τ - η))⁻¹ ≤ D⁻¹ :=
    (inv_le_inv₀ hBpos hDpos).mpr hDle
  have hBinv : (L ^ (τ - η))⁻¹ = L ^ (-(τ - η)) :=
    (Real.rpow_neg hLpos.le (τ - η)).symm
  have hbase : L ^ η ≤ L ^ τ * D⁻¹ := by
    have htmp : L ^ τ * (L ^ (τ - η))⁻¹ ≤ L ^ τ * D⁻¹ :=
      mul_le_mul_of_nonneg_left hDinv (Real.rpow_nonneg hLpos.le _)
    have hpow : L ^ τ * (L ^ (τ - η))⁻¹ = L ^ η := by
      rw [hBinv, ← Real.rpow_add hLpos τ (-(τ - η))]
      congr 1
      ring
    simpa [hpow] using htmp
  have hS : 1 ≤ S ^ α := Real.one_le_rpow hS1 hα0
  have hDinv_pos : 0 < D⁻¹ := inv_pos.mpr hDpos
  have hA_nonneg : 0 ≤ L ^ τ * D⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hLpos.le _) hDinv_pos.le
  calc
    L ^ η ≤ L ^ τ * D⁻¹ := hbase
    _ = L ^ τ * 1 * D⁻¹ := by ring
    _ ≤ L ^ τ * S ^ α * D⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hLpos.le _))
        hDinv_pos.le

/-- Extract `L` from a bound `L^η ≤ exp(C F)`. -/
public lemma le_exp_of_rpow_le_exp
    {L C η F : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (h : L ^ η ≤ Real.exp (C * F)) :
    L ≤ Real.exp ((C / η) * F) := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL η) h
    (show 0 ≤ 1 / η by positivity)
  rw [← Real.rpow_mul hL η (1 / η)] at hpow
  have hmul : η * (1 / η) = 1 := by field_simp [hη.ne']
  rw [hmul, Real.rpow_one] at hpow
  have hright : (Real.exp (C * F)) ^ (1 / η) =
      Real.exp ((C / η) * F) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hη.ne']
  rw [hright] at hpow
  exact hpow

/-- From `exp(E)≤X`, `logX≤exp(CF)` and `L^η≤E`, conclude
`log H ≤ exp((C/η)F)`. -/
public lemma logH_bound_of_X_lower_EalphaD
    {H X R : ℕ} {C η L E F : ℝ}
    (hη0 : 0 < η) (hL : 0 ≤ L)
    (hElower : L ^ η ≤ E)
    (hExp : Real.exp E ≤ (X : ℝ))
    (hbound : Real.log (X : ℝ) ≤ Real.exp (C * F)) :
    L ≤ Real.exp ((C / η) * F) := by
  have hXpos : (0 : ℝ) < (X : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hExp
  have hElogX : E ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos E) hExp
    simpa using h
  have hpow : L ^ η ≤ Real.exp (C * F) :=
    le_trans hElower (le_trans hElogX hbound)
  exact le_exp_of_rpow_le_exp hL hη0 hpow

/-- Full extraction for `EalphaD`: from `exp(EalphaD)≤X`, `logX≤exp(CF)`,
`D(H)≤(logH)^(τ−η)` and `S≥1`, conclude `logH≤exp((C/η)F)`. -/
public lemma logH_bound_of_EalphaD_lower
    {H X R : ℕ} {τ α η C : ℝ} {D : ℝ → ℝ}
    (hη0 : 0 < η) (hα0 : 0 ≤ α)
    (hLpos : 0 < Real.log (H : ℝ))
    (hS1 : 1 ≤ Real.log (Real.log (H : ℝ)))
    (hDpos : 0 < D (H : ℝ))
    (hDle : D (H : ℝ) ≤ (Real.log (H : ℝ)) ^ (τ - η))
    (hExp : Real.exp (EalphaD τ α D (H : ℝ)) ≤ (X : ℝ))
    (hbound : Real.log (X : ℝ) ≤ Real.exp (C * F (R : ℝ))) :
    Real.log (H : ℝ) ≤ Real.exp ((C / η) * F (R : ℝ)) := by
  have hElower : (Real.log (H : ℝ)) ^ η ≤
      EalphaD τ α D (H : ℝ) := by
    simpa [EalphaD, mul_assoc] using
      rpow_eta_le_EalphaD (τ := τ) (α := α) (η := η)
        (L := Real.log (H : ℝ))
        (S := Real.log (Real.log (H : ℝ))) (D := D (H : ℝ))
        hLpos hη0 hα0 hS1 hDpos hDle
  exact logH_bound_of_X_lower_EalphaD (H := H) (X := X) (R := R)
    hη0 hLpos.le hElower hExp hbound

/-- Transfer the weak-pair condition through division by `g`, for any
exponent `E`. -/
public lemma small_after_division_E
    {z x Z X : ℤ} {g : ℕ} {E : ℝ → ℝ}
    (hg : 0 < g)
    (hz : z = Z * (g : ℤ)) (hx : x = X * (g : ℤ))
    (hsmall : (z.natAbs : ℝ) ≤
      (x.natAbs : ℝ) / Real.exp (E (x.natAbs : ℝ)))
    (hE : E (X.natAbs : ℝ) ≤ E (x.natAbs : ℝ)) :
    (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (E (X.natAbs : ℝ)) := by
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
        Real.exp (E (x.natAbs : ℝ)) := by
    simpa [hzabs, hxabs] using hsmall
  have hexp : 0 < Real.exp (E (x.natAbs : ℝ)) := Real.exp_pos _
  have hdiv : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (E (x.natAbs : ℝ)) := by
    rw [le_div_iff₀ hexp] at hsmall' ⊢
    have h' : ((Z.natAbs : ℝ) *
        Real.exp (E (x.natAbs : ℝ))) * (g : ℝ) ≤
        (X.natAbs : ℝ) * (g : ℝ) := by
      calc
        ((Z.natAbs : ℝ) * Real.exp (E (x.natAbs : ℝ))) * (g : ℝ) =
            ((Z.natAbs : ℝ) * (g : ℝ)) *
              Real.exp (E (x.natAbs : ℝ)) := by ring
        _ ≤ (X.natAbs : ℝ) * (g : ℝ) := hsmall'
    exact le_of_mul_le_mul_right h' hgpos
  have hexp_le : Real.exp (E (X.natAbs : ℝ)) ≤
      Real.exp (E (x.natAbs : ℝ)) := Real.exp_le_exp.mpr hE
  calc
    (Z.natAbs : ℝ) ≤
        (X.natAbs : ℝ) / Real.exp (E (x.natAbs : ℝ)) := hdiv
    _ ≤ (X.natAbs : ℝ) / Real.exp (E (X.natAbs : ℝ)) := by
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le

/-- If `g` is small compared with `H`, then `exp(E H)≤X` when `X*g=H`. -/
public lemma exp_E_le_of_g_small
    {X H g : ℕ} {E : ℝ → ℝ}
    (hg : 0 < g) (hH : X * g = H)
    (hgsmall : (g : ℝ) ≤ (H : ℝ) / Real.exp (E (H : ℝ))) :
    Real.exp (E (H : ℝ)) ≤ (X : ℝ) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hexp : 0 < Real.exp (E (H : ℝ)) := Real.exp_pos _
  have hHX : (H : ℝ) = (X : ℝ) * (g : ℝ) := by
    rw [← hH]
    push_cast
    ring
  have h1 : (g : ℝ) * Real.exp (E (H : ℝ)) ≤ (H : ℝ) := by
    have h := hgsmall
    rw [le_div_iff₀ hexp] at h
    linarith
  have h2 : Real.exp (E (H : ℝ)) ≤ (H : ℝ) / (g : ℝ) := by
    rw [le_div_iff₀ hgpos]
    linarith
  rw [hHX] at h2
  field_simp [hgpos.ne'] at h2
  simpa [← hH] using h2

/-- Eventual monotonicity of `EalphaD` under slow variation with
`C_D<τ`. -/
public theorem exists_EalphaD_monotoneOn_of_slow
    {τ α C_D : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hC_D : 0 ≤ C_D) (hCτ : C_D < τ)
    (hD1 : ∀ᶠ u : ℝ in atTop, 1 ≤ D u)
    (hslow : ∀ᶠ u : ℝ in atTop,
      |u * deriv D u / D u| ≤ C_D / Real.log u)
    (hDdiff : ∀ᶠ u : ℝ in atTop, HasDerivAt D (deriv D u) u) :
    ∃ U : ℝ, C0 ≤ U ∧ MonotoneOn (EalphaD τ α D) (Set.Ici U) := by
  obtain ⟨U1, hU1⟩ := eventually_atTop.mp hD1
  obtain ⟨U2, hU2⟩ := eventually_atTop.mp hslow
  obtain ⟨U3, hU3⟩ := eventually_atTop.mp hDdiff
  let U : ℝ := max (max U1 (max U2 U3)) (max C0 (Real.exp (Real.exp 1) + 1))
  have hU1U : U1 ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU2U : U2 ≤ U := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_left _ _)
  have hU3U : U3 ≤ U := by
    dsimp [U]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_left _ _)
  have hC0U : C0 ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have hexpU : Real.exp (Real.exp 1) < U := by
    have h : Real.exp (Real.exp 1) < Real.exp (Real.exp 1) + 1 := by linarith
    exact lt_of_lt_of_le h
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcont : ContinuousOn (EalphaD τ α D) (Set.Ici U) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hUu : U ≤ u := hu
    have h1exp : 1 < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    have h1u : 1 < u := lt_of_lt_of_le (lt_trans h1exp hexpU) hUu
    have hL : 0 < Real.log u := Real.log_pos h1u
    have hLL : 0 < Real.log (Real.log u) := by
      have hexp1_lt_u : Real.exp 1 < u := by
        have h1 : Real.exp 1 < Real.exp (Real.exp 1) :=
          Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))
        exact lt_of_lt_of_le (lt_trans h1 hexpU) hUu
      have h1log : 1 < Real.log u := by
        have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_u
        simpa using h
      exact Real.log_pos h1log
    exact (hasDerivAt_EalphaD (τ := τ) (α := α)
      (hU3 u (le_trans hU3U hUu))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (hU1 u (le_trans hU1U hUu))))
      (lt_trans zero_lt_one h1u) hL hLL).differentiableAt.continuousAt
  have hderiv : ∀ u ∈ Set.Ioi U, 0 < deriv (EalphaD τ α D) u := by
    intro u hu
    have hUu : U ≤ u := le_of_lt hu
    have h1exp : 1 < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    have h1u : 1 < u := lt_of_lt_of_le (lt_trans h1exp hexpU) hUu
    have hu0 : 0 < u := lt_trans zero_lt_one h1u
    have hL : 0 < Real.log u := Real.log_pos h1u
    have hLL : 0 < Real.log (Real.log u) := by
      have hexp1_lt_u : Real.exp 1 < u := by
        have h1 : Real.exp 1 < Real.exp (Real.exp 1) :=
          Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))
        exact lt_of_lt_of_le (lt_trans h1 hexpU) hUu
      have h1log : 1 < Real.log u := by
        have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_u
        simpa using h
      exact Real.log_pos h1log
    have hDpos : 0 < D u := lt_of_lt_of_le zero_lt_one (hU1 u (le_trans hU1U hUu))
    have hder := hasDerivAt_EalphaD (τ := τ) (α := α)
      (hU3 u (le_trans hU3U hUu)) (ne_of_gt hDpos) hu0 hL hLL
    have hEq := u_mul_EalphaDDeriv (τ := τ) (α := α) (D := D)
      (D' := deriv D u) (ne_of_gt hu0) hL.ne' hLL.ne' (ne_of_gt hDpos)
    have hslowu := hU2 u (le_trans hU2U hUu)
    have hupper : u * deriv D u / D u ≤ C_D / Real.log u :=
      le_trans (le_abs_self _) hslowu
    have hbracket : 0 < τ / Real.log u +
        α / (Real.log u * Real.log (Real.log u)) - u * deriv D u / D u := by
      have hdiff : (τ - C_D) / Real.log u ≤
          τ / Real.log u - u * deriv D u / D u := by
        have h : τ / Real.log u - C_D / Real.log u =
            (τ - C_D) / Real.log u := by ring
        linarith
      have hpos : 0 < (τ - C_D) / Real.log u :=
        div_pos (by linarith) hL
      have halpha : 0 ≤ α / (Real.log u * Real.log (Real.log u)) :=
        div_nonneg hα0 (mul_pos hL hLL).le
      linarith
    have hEpos : 0 < EalphaD τ α D u := by
      unfold EalphaD
      positivity
    have hprod : 0 < u * EalphaDDeriv τ α D (deriv D u) u := by
      rw [hEq]
      exact mul_pos hEpos hbracket
    have : 0 < EalphaDDeriv τ α D (deriv D u) u := by nlinarith
    simpa [hder.deriv] using this
  have hmono : StrictMonoOn (EalphaD τ α D) (Set.Ici U) :=
    strictMonoOn_of_deriv_pos (convex_Ici U) hcont (by
      intro u hu
      rw [interior_Ici] at hu
      exact hderiv u hu)
  exact ⟨U, hC0U, hmono.monotoneOn⟩

/-- Generic `(W)`-transfer for any exponent `E`: monotonicity of
`u ↦ u / exp (E u)` transfers a small pair to `c`. -/
public theorem G_of_small_pair_of_monotone
    {a c g H z : ℕ} {E : ℝ → ℝ} {C : ℝ}
    (hg : 0 < g) (hHpos : 0 < H) (hHcg : H ≤ c * g)
    (hag : a * g ≤ z)
    (hz : (z : ℝ) ≤ (H : ℝ) / Real.exp (E (H : ℝ)))
    (hE : E ((H : ℝ) / (g : ℝ)) ≤ E (H : ℝ))
    (hC : C ≤ (H : ℝ) / (g : ℝ))
    (hmono : MonotoneOn (fun u : ℝ => u / Real.exp (E u)) (Set.Ici C)) :
    (a : ℝ) ≤ (c : ℝ) / Real.exp (E (c : ℝ)) := by
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hagR : (a : ℝ) * (g : ℝ) ≤ (z : ℝ) := by exact_mod_cast hag
  have ha_le : (a : ℝ) ≤
      ((H : ℝ) / Real.exp (E (H : ℝ))) / (g : ℝ) := by
    rw [le_div_iff₀ hgpos]
    calc
      (a : ℝ) * (g : ℝ) ≤ (z : ℝ) := hagR
      _ ≤ (H : ℝ) / Real.exp (E (H : ℝ)) := hz
  have hHcgR : (H : ℝ) ≤ (c : ℝ) * (g : ℝ) := by exact_mod_cast hHcg
  have hHdivc : (H : ℝ) / (g : ℝ) ≤ (c : ℝ) := by
    rw [div_le_iff₀ hgpos]
    exact hHcgR
  have hEexp : Real.exp (E ((H : ℝ) / (g : ℝ))) ≤
      Real.exp (E (H : ℝ)) := Real.exp_le_exp.mpr hE
  have hmid : ((H : ℝ) / Real.exp (E (H : ℝ))) / (g : ℝ) ≤
      ((H : ℝ) / (g : ℝ)) / Real.exp (E ((H : ℝ) / (g : ℝ))) := by
    have hnum : ((H : ℝ) / Real.exp (E (H : ℝ))) / (g : ℝ) =
        ((H : ℝ) / (g : ℝ)) / Real.exp (E (H : ℝ)) := by
      field_simp [hgpos.ne']
    rw [hnum]
    gcongr
  have hmono' : ((H : ℝ) / (g : ℝ)) / Real.exp (E ((H : ℝ) / (g : ℝ))) ≤
      (c : ℝ) / Real.exp (E (c : ℝ)) :=
    hmono hC (le_trans hC hHdivc) hHdivc
  exact le_trans ha_le (le_trans hmid hmono')

/-- Monotonicity of `GalphaD` from the scalar bound on its derivative. -/
public theorem Galphad_monotoneOn_of_scalar_bound
    {τ α U : ℝ} {D : ℝ → ℝ}
    (hC0 : C0 ≤ U)
    (hcont : ContinuousOn (GalphaD τ α D) (Set.Ici U))
    (hD : ∀ u, U < u → HasDerivAt D (deriv D u) u)
    (hDu : ∀ u, U < u → D u ≠ 0)
    (hbound : ∀ u, U < u →
      u * EalphaDDeriv τ α D (deriv D u) u ≤ 1 / 2) :
    MonotoneOn (GalphaD τ α D) (Set.Ici U) := by
  have hmono : StrictMonoOn (GalphaD τ α D) (Set.Ici U) :=
    strictMonoOn_of_deriv_pos (convex_Ici U) hcont (by
      intro u hu
      rw [interior_Ici] at hu
      have hC0u : C0 < u := lt_of_le_of_lt hC0 hu
      have hu0 : 0 < u := lt_trans (lt_trans zero_lt_one one_lt_C0) hC0u
      have hL : 0 < Real.log u :=
        lt_trans zero_lt_one (one_lt_log_of_C0_le (le_of_lt hC0u))
      have hLL : 0 < Real.log (Real.log u) :=
        Real.log_pos (one_lt_log_of_C0_le (le_of_lt hC0u))
      have hderiv := hasDerivAt_GalphaD (τ := τ) (α := α)
        (hD u hu) (hDu u hu) hu0 hL hLL
      have hpos : 0 < Real.exp (-EalphaD τ α D u) *
          (1 - u * EalphaDDeriv τ α D (deriv D u) u) := by
        have h1 : 0 < 1 - u * EalphaDDeriv τ α D (deriv D u) u := by
          linarith [hbound u hu]
        positivity
      simpa [hderiv.deriv] using hpos)
  exact hmono.monotoneOn

/-- Eventual monotonicity of `GalphaD` under slow variation of `D`. -/
public theorem exists_Galphad_monotoneOn_of_slow
    {τ α C_D : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hC_D : 0 ≤ C_D) (hCτ : C_D < τ)
    (hD1 : ∀ᶠ u : ℝ in atTop, 1 ≤ D u)
    (hslow : ∀ᶠ u : ℝ in atTop,
      |u * deriv D u / D u| ≤ C_D / Real.log u)
    (hDdiff : ∀ᶠ u : ℝ in atTop, HasDerivAt D (deriv D u) u) :
    ∃ U : ℝ, C0 ≤ U ∧ MonotoneOn (GalphaD τ α D) (Set.Ici U) := by
  obtain ⟨U0, hU0⟩ := eventually_atTop.mp
    (eventually_u_mul_EalphaDDeriv_le_half (τ := τ) (α := α)
      (C_D := C_D) (D := D) (D' := deriv D)
      hτ0 hτ1 hα0 hα1 hC_D hCτ hD1 hslow)
  obtain ⟨U1, hU1⟩ := eventually_atTop.mp hD1
  obtain ⟨U2, hU2⟩ := eventually_atTop.mp hslow
  obtain ⟨U3, hU3⟩ := eventually_atTop.mp hDdiff
  let U : ℝ := max (max U0 (max U1 (max U2 U3)))
    (max C0 (Real.exp (Real.exp 1) + 1))
  have hU0U : U0 ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU1U : U1 ≤ U := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_left _ _)
  have hU2U : U2 ≤ U := by
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_left _ _)
  have hU3U : U3 ≤ U := by
    dsimp [U]
    exact le_trans (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hC0U : C0 ≤ U := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hexpU : Real.exp (Real.exp 1) < U := by
    have h : Real.exp (Real.exp 1) < Real.exp (Real.exp 1) + 1 := by linarith
    exact lt_of_lt_of_le h
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlogU_gt : Real.exp 1 < Real.log U := by
    have hpos : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
    have h := Real.log_lt_log hpos hexpU
    simpa using h
  have hscalar : ∀ u, U < u →
      u * EalphaDDeriv τ α D (deriv D u) u ≤ 1 / 2 := by
    intro u hu
    exact hU0 u (le_trans hU0U (le_of_lt hu))
  have hcont : ContinuousOn (GalphaD τ α D) (Set.Ici U) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hUu : U ≤ u := hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_trans zero_lt_one one_lt_C0)
      (le_trans hC0U hUu)
    have h1exp : 1 < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    have h1u : 1 < u := lt_of_lt_of_le (lt_trans h1exp hexpU) hUu
    have hL : 0 < Real.log u := Real.log_pos h1u
    have hexp1_lt_u : Real.exp 1 < u := by
      have h1 : Real.exp 1 < Real.exp (Real.exp 1) :=
        Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))
      exact lt_of_lt_of_le (lt_trans h1 hexpU) hUu
    have hlogu_gt : 1 < Real.log u := by
      have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_u
      simpa using h
    have hLL : 0 < Real.log (Real.log u) := Real.log_pos hlogu_gt
    exact (hasDerivAt_GalphaD (τ := τ) (α := α)
      (hU3 u (le_trans hU3U hUu))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (hU1 u (le_trans hU1U hUu))))
      hu0 hL hLL).differentiableAt.continuousAt
  refine ⟨U, hC0U, Galphad_monotoneOn_of_scalar_bound hC0U hcont
    (fun u hu => hU3 u (le_trans hU3U (le_of_lt hu)))
    (fun u hu => ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hU1 u (le_trans hU1U (le_of_lt hu)))))
    hscalar⟩


/-- Slow-variation data for `D`, bundled. -/
public structure WDSlow (τ α C_D : ℝ) (D : ℝ → ℝ) : Prop where
  hτ0 : 0 < τ
  hτ1 : τ < 1
  hα0 : 0 ≤ α
  hα1 : α ≤ 1
  hC_D : 0 ≤ C_D
  hCτ : C_D < τ
  hD1 : ∀ᶠ u : ℝ in atTop, 1 ≤ D u
  hslow : ∀ᶠ u : ℝ in atTop,
    |u * deriv D u / D u| ≤ C_D / Real.log u
  hDdiff : ∀ᶠ u : ℝ in atTop, HasDerivAt D (deriv D u) u

/-- A threshold beyond which `GalphaD` is monotone. -/
public noncomputable def GmonoK
    (τ α C_D : ℝ) (D : ℝ → ℝ) (h : WDSlow τ α C_D D) : ℝ :=
  Classical.choose (exists_Galphad_monotoneOn_of_slow
    h.hτ0 h.hτ1 h.hα0 h.hα1 h.hC_D h.hCτ h.hD1 h.hslow h.hDdiff)

/-- Specification of `GmonoK`. -/
public theorem GmonoK_spec
    {τ α C_D : ℝ} {D : ℝ → ℝ} (h : WDSlow τ α C_D D) :
    C0 ≤ GmonoK τ α C_D D h ∧
      MonotoneOn (GalphaD τ α D) (Set.Ici (GmonoK τ α C_D D h)) :=
  Classical.choose_spec (exists_Galphad_monotoneOn_of_slow
    h.hτ0 h.hτ1 h.hα0 h.hα1 h.hC_D h.hCτ h.hD1 h.hslow h.hDdiff)

/-- A threshold beyond which `EalphaD` is monotone. -/
public noncomputable def EmonoK
    (τ α C_D : ℝ) (D : ℝ → ℝ) (h : WDSlow τ α C_D D) : ℝ :=
  Classical.choose (exists_EalphaD_monotoneOn_of_slow
    h.hτ0 h.hα0 h.hα1 h.hC_D h.hCτ h.hD1 h.hslow h.hDdiff)

/-- Specification of `EmonoK`. -/
public theorem EmonoK_spec
    {τ α C_D : ℝ} {D : ℝ → ℝ} (h : WDSlow τ α C_D D) :
    C0 ≤ EmonoK τ α C_D D h ∧
      MonotoneOn (EalphaD τ α D) (Set.Ici (EmonoK τ α C_D D h)) :=
  Classical.choose_spec (exists_EalphaD_monotoneOn_of_slow
    h.hτ0 h.hα0 h.hα1 h.hC_D h.hCτ h.hD1 h.hslow h.hDdiff)

end FourTermABC
