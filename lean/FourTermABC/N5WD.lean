module

public import FourTermABC.N5WDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
  N5WD.lean

  The `(W)` scale with a general `D` factor:

      E(u) = (log u)^τ (log log u)^α / D(u),
      G(u) = u / exp(E(u)).

  This file only computes the derivative of `G`; monotonicity under a
  slow-variation bound on `D` is the next step.
-/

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

end FourTermABC
