module

/-
  Basic.lean
  First Lean file for the four-term-abc-weak-pair repository.

  Contains the coprimality lemma from Step 1 of note 04:

    If x₁ + x₂ + x₃ + x₄ = 0 with x₁, x₂, x₃, x₄ pairwise coprime
    and y = x₁ + x₂, then gcd(y, x₃) = gcd(y, x₄) = 1.
-/

import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

namespace FourTermABC

/-- If `x₁ + x₂ + x₃ + x₄ = 0` and `IsCoprime x₃ x₄`, then
`IsCoprime (x₁ + x₂) x₃`. -/
theorem isCoprime_add_add_of_sum_zero
    (x₁ x₂ x₃ x₄ : ℤ)
    (h_sum : x₁ + x₂ + x₃ + x₄ = 0)
    (h_34 : IsCoprime x₃ x₄) :
    IsCoprime (x₁ + x₂) x₃ := by
  obtain ⟨u, v, huv⟩ := h_34
  refine ⟨-v, u - v, ?_⟩
  have hx₄ : x₄ = -(x₁ + x₂) - x₃ := by linarith
  rw [hx₄] at huv
  linear_combination huv

/-- Symmetric version: `IsCoprime (x₁ + x₂) x₄`. -/
theorem isCoprime_add_add_of_sum_zero'
    (x₁ x₂ x₃ x₄ : ℤ)
    (h_sum : x₁ + x₂ + x₃ + x₄ = 0)
    (h_34 : IsCoprime x₃ x₄) :
    IsCoprime (x₁ + x₂) x₄ := by
  obtain ⟨u, v, huv⟩ := h_34
  refine ⟨-u, v - u, ?_⟩
  have hx₃ : x₃ = -(x₁ + x₂) - x₄ := by linarith
  rw [hx₃] at huv
  linear_combination huv

/-- Combined statement. -/
theorem isCoprime_pair_compl
    (x₁ x₂ x₃ x₄ : ℤ)
    (h_sum : x₁ + x₂ + x₃ + x₄ = 0)
    (h_34 : IsCoprime x₃ x₄) :
    IsCoprime (x₁ + x₂) x₃ ∧ IsCoprime (x₁ + x₂) x₄ :=
  ⟨isCoprime_add_add_of_sum_zero  x₁ x₂ x₃ x₄ h_sum h_34,
   isCoprime_add_add_of_sum_zero' x₁ x₂ x₃ x₄ h_sum h_34⟩

/-- Corollary in terms of `Int.gcd`. -/
theorem gcd_pair_compl
    (x₁ x₂ x₃ x₄ : ℤ)
    (h_sum : x₁ + x₂ + x₃ + x₄ = 0)
    (h_34 : IsCoprime x₃ x₄) :
    (x₁ + x₂).gcd x₃ = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp
    (isCoprime_add_add_of_sum_zero x₁ x₂ x₃ x₄ h_sum h_34)

end FourTermABC