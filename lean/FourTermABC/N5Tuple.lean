module

public import FourTermABC.N5Five
public import FourTermABC.N5Basic

/-!
  N5Tuple.lean

  Final five-term wrapper: instantiate the small-pair theorem with
  `H = maxAbs5` and `z = x₀+x₁+x₂`.  All mathematical content is in
  `N5Five.conditional_n5_pair`; this file only passes the tuple data.
-/

namespace FourTermABC

/-- **Per-instance** conditional `n = 5` bound for a five-term tuple
with a small nonzero pair sum `z = x₀+x₁+x₂`.

This is *not* the paper's uniform theorem: the constant `C'` is
quantified after the tuple, and `R` is a free parameter.  See
`notes/51_lean_audit_findings.md`. -/
public theorem conditional_n5_tuple_per_instance
    (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H R R' : ℕ) {τ C₀ : ℝ}
    (hτ0 : 0 < τ)
    (_hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 0)
    (_hpair : PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄)
    (_hHdef : H = maxAbs5 x₀ x₁ x₂ x₃ x₄)
    (_hzdef : z = x₀ + x₁ + x₂)
    (hx₀H : x₀.natAbs = H)
    (hHgt1 : 1 < H)
    (hz : z ≠ 0) (hne : z ≠ x₀)
    (hsmall : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hsmall_lt : z.natAbs < H)
    (hR2 : 2 ≤ R) (hC₀ : 1 ≤ C₀)
    (hR'eq : (R' : ℝ) = C₀ * (R : ℝ) ^ 2)
    (hH1 : rad (x₀ * (z - x₀)) ≤ R')
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀))
    (hC₀exp : C₀ ≤ Real.exp (Wexp τ (H : ℝ)))
    (hC0exp : C0 ≤ Real.exp (Wexp τ (H : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  have hx₀ : x₀ ≠ 0 := by
    intro h
    rw [h] at hx₀H
    simp at hx₀H
    omega
  exact conditional_n5_pair z x₀ H R R' (τ := τ) (C₀ := C₀)
    hτ0 hHgt1 hz hx₀ hne hx₀H hsmall hsmall_lt
    hR2 hC₀ hR'eq hH1 hmono hC₀exp hC0exp

end FourTermABC
