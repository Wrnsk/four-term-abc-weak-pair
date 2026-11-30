module

public import FourTermABC.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
  Reduction.lean

  Step 1 of `notes/04_four_term_weakened.md`: an admissible quadruple with a
  small pair sum reduces to a pairwise coprime triple `(a, b, c)` with
  `a + b = c = H`, `a = |x₁ + x₂|`, and `b * c` dividing the full product.
  Theorem 2.2 of Pasten--Sepúlveda-Manso is *not* used here; this file only
  formalizes the combinatorial reduction.  `rad` and `log_k^*` are not needed.
-/

namespace FourTermABC

open FourTermABC

/-- Pairwise coprimality of four integers. -/
public def PairwiseCoprime4 (x₁ x₂ x₃ x₄ : ℤ) : Prop :=
  IsCoprime x₁ x₂ ∧ IsCoprime x₁ x₃ ∧ IsCoprime x₁ x₄ ∧
  IsCoprime x₂ x₃ ∧ IsCoprime x₂ x₄ ∧ IsCoprime x₃ x₄

/-- `H = max (|x₁|, |x₂|, |x₃|, |x₄|)`. -/
public def maxAbs4 (x₁ x₂ x₃ x₄ : ℤ) : ℕ :=
  max (max x₁.natAbs x₂.natAbs) (max x₃.natAbs x₄.natAbs)

/-- If `|b| ≤ |a|` and `|a + b| < |a|`, then `|a| = |a + b| + |b|`.
This is the sign-analysis lemma behind Cases A and B of Step 1. -/
public lemma natAbs_eq_add_of_natAbs_add_lt {a b : ℤ}
    (hb : b.natAbs ≤ a.natAbs)
    (h : (a + b).natAbs < a.natAbs) :
    a.natAbs = (a + b).natAbs + b.natAbs := by
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb0 | hb0
    · have hab : 0 ≤ a + b := by omega
      have hgoal : (a.natAbs : ℤ) = ((a + b).natAbs : ℤ) + (b.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb0, Int.natAbs_of_nonneg hab]
        omega
      exact_mod_cast hgoal
    · have hb' : 0 ≤ -b := by omega
      have hbZ : -b ≤ a := by
        have h1 : (b.natAbs : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast hb
        rwa [show (b.natAbs : ℤ) = -b by
              rw [← Int.natAbs_neg b, Int.natAbs_of_nonneg hb'],
             Int.natAbs_of_nonneg ha] at h1
      have hab : 0 ≤ a + b := by omega
      have hgoal : (a.natAbs : ℤ) = ((a + b).natAbs : ℤ) + (b.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hab,
            show (b.natAbs : ℤ) = -b by
              rw [← Int.natAbs_neg b, Int.natAbs_of_nonneg hb']]
        ring
      exact_mod_cast hgoal
  · rcases le_total 0 b with hb0 | hb0
    · have ha' : 0 ≤ -a := by omega
      have hbZ : b ≤ -a := by
        have h1 : (b.natAbs : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast hb
        rwa [show (a.natAbs : ℤ) = -a by
              rw [← Int.natAbs_neg a, Int.natAbs_of_nonneg ha'],
             Int.natAbs_of_nonneg hb0] at h1
      have hab : a + b ≤ 0 := by omega
      have hgoal : (a.natAbs : ℤ) = ((a + b).natAbs : ℤ) + (b.natAbs : ℤ) := by
        rw [show (a.natAbs : ℤ) = -a by
              rw [← Int.natAbs_neg a, Int.natAbs_of_nonneg ha'],
            Int.natAbs_of_nonneg hb0,
            show ((a + b).natAbs : ℤ) = -(a + b) by
              rw [← Int.natAbs_neg (a + b),
                  Int.natAbs_of_nonneg (by omega : 0 ≤ -(a + b))]]
        ring
      exact_mod_cast hgoal
    · exfalso
      have h1 : ((a + b).natAbs : ℤ) = -(a + b) := by
        rw [← Int.natAbs_neg (a + b),
            Int.natAbs_of_nonneg (by omega : 0 ≤ -(a + b))]
      have h2 : (a.natAbs : ℤ) = -a := by
        rw [← Int.natAbs_neg a, Int.natAbs_of_nonneg (by omega : 0 ≤ -a)]
      have hZ : ((a + b).natAbs : ℤ) < (a.natAbs : ℤ) := by exact_mod_cast h
      rw [h1, h2] at hZ
      omega

/-- `H` is one of the four absolute values. -/
public lemma maxAbs4_eq (x₁ x₂ x₃ x₄ : ℤ) :
    maxAbs4 x₁ x₂ x₃ x₄ = x₁.natAbs ∨
    maxAbs4 x₁ x₂ x₃ x₄ = x₂.natAbs ∨
    maxAbs4 x₁ x₂ x₃ x₄ = x₃.natAbs ∨
    maxAbs4 x₁ x₂ x₃ x₄ = x₄.natAbs := by
  unfold maxAbs4
  have h : max (max x₁.natAbs x₂.natAbs) (max x₃.natAbs x₄.natAbs) =
      max (max x₁.natAbs x₂.natAbs) (max x₃.natAbs x₄.natAbs) := rfl
  rcases max_eq_iff.mp h with ⟨h12, _⟩ | ⟨h34, _⟩
  · rcases max_eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h2.symm)
  · rcases max_eq_iff.mp h34 with ⟨h3, _⟩ | ⟨h4, _⟩
    · exact Or.inr (Or.inr (Or.inl h3.symm))
    · exact Or.inr (Or.inr (Or.inr h4.symm))

/-- The small pair sum is non-zero.  This is the `y ≠ 0` step of note 04. -/
public lemma y_ne_zero
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hH : 2 ≤ maxAbs4 x₁ x₂ x₃ x₄) :
    x₁ + x₂ ≠ 0 := by
  intro h
  have hx2 : x₂ = -x₁ := by linarith
  have hx4 : x₄ = -x₃ := by linarith
  have hc12 : IsCoprime x₁ (-x₁) := by
    simpa [hx2] using hcop.1
  have hunit : IsUnit x₁ := hc12.isUnit_of_dvd ⟨-1, by ring⟩
  have hx1 : x₁.natAbs = 1 := by
    rcases (Int.isUnit_iff.mp hunit) with h1 | h1 <;> simp [h1]
  have hc34 : IsCoprime x₃ (-x₃) := by
    simpa [hx4] using hcop.2.2.2.2.2
  have hunit3 : IsUnit x₃ := hc34.isUnit_of_dvd ⟨-1, by ring⟩
  have hx3 : x₃.natAbs = 1 := by
    rcases (Int.isUnit_iff.mp hunit3) with h3 | h3 <;> simp [h3]
  have hx2' : x₂.natAbs = 1 := by
    rw [hx2, Int.natAbs_neg, hx1]
  have hx4' : x₄.natAbs = 1 := by
    rw [hx4, Int.natAbs_neg, hx3]
  have hH1 : maxAbs4 x₁ x₂ x₃ x₄ = 1 := by
    simp [maxAbs4, hx1, hx2', hx3, hx4']
  omega

/-- Case A of Step 1: `H = |x₁|`. -/
private lemma case_A1
    (x₁ x₂ x₃ x₄ : ℤ)
    (_hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : maxAbs4 x₁ x₂ x₃ x₄ = x₁.natAbs)
    (hy : (x₁ + x₂).natAbs < maxAbs4 x₁ x₂ x₃ x₄)
    (hy0 : x₁ + x₂ ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = maxAbs4 x₁ x₂ x₃ x₄ ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs := by
  have hx2_le : x₂.natAbs ≤ x₁.natAbs := by
    have hle : x₂.natAbs ≤ maxAbs4 x₁ x₂ x₃ x₄ := by
      simp only [maxAbs4]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    rwa [hH] at hle
  have h : (x₁ + x₂).natAbs < x₁.natAbs := by
    rw [← hH]
    exact hy
  have hsum_abs : x₁.natAbs = (x₁ + x₂).natAbs + x₂.natAbs :=
    natAbs_eq_add_of_natAbs_add_lt hx2_le h
  have hyx2 : IsCoprime (x₁ + x₂) x₂ := by
    simpa using hcop.1.add_mul_left_left (1 : ℤ)
  have hyx1 : IsCoprime (x₁ + x₂) x₁ := by
    simpa [add_comm] using hcop.1.symm.add_mul_left_left (1 : ℤ)
  refine ⟨(x₁ + x₂).natAbs, x₂.natAbs, x₁.natAbs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr hy0
  · exact Int.natAbs_pos.mpr hne.2.1
  · exact Int.natAbs_pos.mpr hne.1
  · omega
  · exact hH.symm
  · exact Int.isCoprime_iff_nat_coprime.mp hyx2
  · exact Int.isCoprime_iff_nat_coprime.mp hyx1
  · exact (Int.isCoprime_iff_nat_coprime.mp hcop.1).symm
  · rfl
  · refine ⟨x₃.natAbs * x₄.natAbs, ?_⟩
    ring

/-- Case A of Step 1: `H = |x₂|`. -/
private lemma case_A2
    (x₁ x₂ x₃ x₄ : ℤ)
    (_hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : maxAbs4 x₁ x₂ x₃ x₄ = x₂.natAbs)
    (hy : (x₁ + x₂).natAbs < maxAbs4 x₁ x₂ x₃ x₄)
    (hy0 : x₁ + x₂ ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = maxAbs4 x₁ x₂ x₃ x₄ ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs := by
  have hx1_le : x₁.natAbs ≤ x₂.natAbs := by
    have hle : x₁.natAbs ≤ maxAbs4 x₁ x₂ x₃ x₄ := by
      simp only [maxAbs4]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    rwa [hH] at hle
  have h : (x₁ + x₂).natAbs < x₂.natAbs := by
    rw [← hH]
    exact hy
  have h' : (x₂ + x₁).natAbs < x₂.natAbs := by
    simpa [add_comm] using h
  have hsum_abs : x₂.natAbs = (x₁ + x₂).natAbs + x₁.natAbs := by
    simpa [add_comm] using natAbs_eq_add_of_natAbs_add_lt hx1_le h'
  have hyx1 : IsCoprime (x₁ + x₂) x₁ := by
    simpa [add_comm] using hcop.1.symm.add_mul_left_left (1 : ℤ)
  have hyx2 : IsCoprime (x₁ + x₂) x₂ := by
    simpa using hcop.1.add_mul_left_left (1 : ℤ)
  refine ⟨(x₁ + x₂).natAbs, x₁.natAbs, x₂.natAbs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr hy0
  · exact Int.natAbs_pos.mpr hne.1
  · exact Int.natAbs_pos.mpr hne.2.1
  · omega
  · exact hH.symm
  · exact Int.isCoprime_iff_nat_coprime.mp hyx1
  · exact Int.isCoprime_iff_nat_coprime.mp hyx2
  · exact Int.isCoprime_iff_nat_coprime.mp hcop.1
  · rfl
  · refine ⟨x₃.natAbs * x₄.natAbs, ?_⟩
    ring

/-- Case B of Step 1: `H = |x₃|`. -/
private lemma case_B1
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : maxAbs4 x₁ x₂ x₃ x₄ = x₃.natAbs)
    (hy : (x₁ + x₂).natAbs < maxAbs4 x₁ x₂ x₃ x₄)
    (hy0 : x₁ + x₂ ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = maxAbs4 x₁ x₂ x₃ x₄ ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs := by
  have hx34 : x₃ + x₄ = -(x₁ + x₂) := by linarith
  have hx4_le : x₄.natAbs ≤ x₃.natAbs := by
    have hle : x₄.natAbs ≤ maxAbs4 x₁ x₂ x₃ x₄ := by
      simp only [maxAbs4]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    rwa [hH] at hle
  have h : (x₃ + x₄).natAbs < x₃.natAbs := by
    rw [hx34, Int.natAbs_neg, ← hH]
    exact hy
  have hsum_abs : x₃.natAbs = (x₁ + x₂).natAbs + x₄.natAbs := by
    have h' := natAbs_eq_add_of_natAbs_add_lt hx4_le h
    rwa [hx34, Int.natAbs_neg] at h'
  have hyx3 : IsCoprime (x₁ + x₂) x₃ :=
    isCoprime_add_add_of_sum_zero x₁ x₂ x₃ x₄ hsum hcop.2.2.2.2.2
  have hyx4 : IsCoprime (x₁ + x₂) x₄ :=
    isCoprime_add_add_of_sum_zero' x₁ x₂ x₃ x₄ hsum hcop.2.2.2.2.2
  refine ⟨(x₁ + x₂).natAbs, x₄.natAbs, x₃.natAbs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr hy0
  · exact Int.natAbs_pos.mpr hne.2.2.2
  · exact Int.natAbs_pos.mpr hne.2.2.1
  · omega
  · exact hH.symm
  · exact Int.isCoprime_iff_nat_coprime.mp hyx4
  · exact Int.isCoprime_iff_nat_coprime.mp hyx3
  · exact (Int.isCoprime_iff_nat_coprime.mp hcop.2.2.2.2.2).symm
  · rfl
  · refine ⟨x₁.natAbs * x₂.natAbs, ?_⟩
    ring

/-- Case B of Step 1: `H = |x₄|`. -/
private lemma case_B2
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : maxAbs4 x₁ x₂ x₃ x₄ = x₄.natAbs)
    (hy : (x₁ + x₂).natAbs < maxAbs4 x₁ x₂ x₃ x₄)
    (hy0 : x₁ + x₂ ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = maxAbs4 x₁ x₂ x₃ x₄ ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs := by
  have hx34 : x₃ + x₄ = -(x₁ + x₂) := by linarith
  have hx3_le : x₃.natAbs ≤ x₄.natAbs := by
    have hle : x₃.natAbs ≤ maxAbs4 x₁ x₂ x₃ x₄ := by
      simp only [maxAbs4]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    rwa [hH] at hle
  have h : (x₃ + x₄).natAbs < x₄.natAbs := by
    rw [hx34, Int.natAbs_neg, ← hH]
    exact hy
  have h' : (x₄ + x₃).natAbs < x₄.natAbs := by
    simpa [add_comm] using h
  have hsum_abs : x₄.natAbs = (x₁ + x₂).natAbs + x₃.natAbs := by
    have h'' := natAbs_eq_add_of_natAbs_add_lt hx3_le h'
    rw [add_comm x₄ x₃, hx34, Int.natAbs_neg] at h''
    exact h''
  have hyx3 : IsCoprime (x₁ + x₂) x₃ :=
    isCoprime_add_add_of_sum_zero x₁ x₂ x₃ x₄ hsum hcop.2.2.2.2.2
  have hyx4 : IsCoprime (x₁ + x₂) x₄ :=
    isCoprime_add_add_of_sum_zero' x₁ x₂ x₃ x₄ hsum hcop.2.2.2.2.2
  refine ⟨(x₁ + x₂).natAbs, x₃.natAbs, x₄.natAbs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr hy0
  · exact Int.natAbs_pos.mpr hne.2.2.1
  · exact Int.natAbs_pos.mpr hne.2.2.2
  · omega
  · exact hH.symm
  · exact Int.isCoprime_iff_nat_coprime.mp hyx3
  · exact Int.isCoprime_iff_nat_coprime.mp hyx4
  · exact Int.isCoprime_iff_nat_coprime.mp hcop.2.2.2.2.2
  · rfl
  · refine ⟨x₁.natAbs * x₂.natAbs, ?_⟩
    ring

/-- **Step 1 of note 04, formalized.**  An admissible quadruple with a small
pair sum produces a pairwise coprime triple `(a, b, c)` with `a + b = c = H`,
`a = |x₁ + x₂|`, and `b * c` dividing the full product. -/
public theorem exists_triple
    (x₁ x₂ x₃ x₄ : ℤ)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (hcop : PairwiseCoprime4 x₁ x₂ x₃ x₄)
    (hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0)
    (hH : 2 ≤ maxAbs4 x₁ x₂ x₃ x₄)
    (hy : (x₁ + x₂).natAbs < maxAbs4 x₁ x₂ x₃ x₄) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = maxAbs4 x₁ x₂ x₃ x₄ ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      a = (x₁ + x₂).natAbs ∧
      b * c ∣ x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs := by
  have hy0 : x₁ + x₂ ≠ 0 := y_ne_zero x₁ x₂ x₃ x₄ hsum hcop hH
  rcases maxAbs4_eq x₁ x₂ x₃ x₄ with h1 | h2 | h3 | h4
  · exact case_A1 x₁ x₂ x₃ x₄ hsum hcop hne h1 hy hy0
  · exact case_A2 x₁ x₂ x₃ x₄ hsum hcop hne h2 hy hy0
  · exact case_B1 x₁ x₂ x₃ x₄ hsum hcop hne h3 hy hy0
  · exact case_B2 x₁ x₂ x₃ x₄ hsum hcop hne h4 hy hy0
