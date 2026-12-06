module

public import FourTermABC.Basic
import Mathlib.Tactic

/-!
  N5Basic.lean

  Basic definitions for the `n = 5` conditional case: pairwise
  coprimality of five integers and the maximum absolute value.

  This is the definitional layer for the planned `ConditionalN5.lean`
  (see `notes/22_lean_n5_plan.md`).  No analytic input is used here.
-/

namespace FourTermABC

/-- Pairwise coprimality of five integers. -/
@[expose] public def PairwiseCoprime5 (x₀ x₁ x₂ x₃ x₄ : ℤ) : Prop :=
  IsCoprime x₀ x₁ ∧ IsCoprime x₀ x₂ ∧ IsCoprime x₀ x₃ ∧
  IsCoprime x₀ x₄ ∧ IsCoprime x₁ x₂ ∧ IsCoprime x₁ x₃ ∧
  IsCoprime x₁ x₄ ∧ IsCoprime x₂ x₃ ∧ IsCoprime x₂ x₄ ∧
  IsCoprime x₃ x₄

/-- `H = max (|x₀|, |x₁|, |x₂|, |x₃|, |x₄|)`. -/
public def maxAbs5 (x₀ x₁ x₂ x₃ x₄ : ℤ) : ℕ :=
  max (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)) x₄.natAbs

/-- `H` is one of the five absolute values. -/
public lemma maxAbs5_eq (x₀ x₁ x₂ x₃ x₄ : ℤ) :
    maxAbs5 x₀ x₁ x₂ x₃ x₄ = x₀.natAbs ∨
    maxAbs5 x₀ x₁ x₂ x₃ x₄ = x₁.natAbs ∨
    maxAbs5 x₀ x₁ x₂ x₃ x₄ = x₂.natAbs ∨
    maxAbs5 x₀ x₁ x₂ x₃ x₄ = x₃.natAbs ∨
    maxAbs5 x₀ x₁ x₂ x₃ x₄ = x₄.natAbs := by
  unfold maxAbs5
  have h : max (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)) x₄.natAbs =
      max (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)) x₄.natAbs := rfl
  rcases max_eq_iff.mp h with ⟨h1234, _⟩ | ⟨h5, _⟩
  · rcases max_eq_iff.mp h1234 with ⟨h12, _⟩ | ⟨h34, _⟩
    · rcases max_eq_iff.mp h12 with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact Or.inl h0.symm
      · exact Or.inr (Or.inl h1.symm)
    · rcases max_eq_iff.mp h34 with ⟨h2, _⟩ | ⟨h3, _⟩
      · exact Or.inr (Or.inr (Or.inl h2.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5.symm)))

/-- Every `|x_i|` is at most `maxAbs5`. -/
public lemma natAbs_le_maxAbs5 (x₀ x₁ x₂ x₃ x₄ : ℤ) :
    x₀.natAbs ≤ maxAbs5 x₀ x₁ x₂ x₃ x₄ ∧
    x₁.natAbs ≤ maxAbs5 x₀ x₁ x₂ x₃ x₄ ∧
    x₂.natAbs ≤ maxAbs5 x₀ x₁ x₂ x₃ x₄ ∧
    x₃.natAbs ≤ maxAbs5 x₀ x₁ x₂ x₃ x₄ ∧
    x₄.natAbs ≤ maxAbs5 x₀ x₁ x₂ x₃ x₄ := by
  unfold maxAbs5
  omega

end FourTermABC
