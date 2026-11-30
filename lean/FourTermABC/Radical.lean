module

public import FourTermABC.Reduction
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
  Radical.lean

  The squarefree kernel `rad`, and the interface between the Step-1
  reduction and the note's hypothesis: from `b * c ∣ product` we get
  `rad (b * c) ∣ rad (x₁ x₂ x₃ x₄)`, i.e. the note's `R' | R`.
-/

namespace FourTermABC

/-- The squarefree kernel of an integer, as a natural number. -/
@[expose] public noncomputable def rad (n : ℤ) : ℕ :=
  (UniqueFactorizationMonoid.radical n).natAbs

/-- Radical is monotone under divisibility (for non-zero targets). -/
public lemma rad_dvd_rad_of_dvd {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) :
    rad a ∣ rad b := by
  have h' : UniqueFactorizationMonoid.radical a ∣ UniqueFactorizationMonoid.radical b :=
    UniqueFactorizationMonoid.radical_dvd_radical h hb
  simpa [rad] using Int.natAbs_dvd_natAbs.mpr h'

/-- Natural-number version, convenient for `b * c ∣ product`. -/
public lemma rad_nat_dvd_rad_nat {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    rad (m : ℤ) ∣ rad (n : ℤ) := by
  have hZ : (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast h
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  exact rad_dvd_rad_of_dvd hZ hnZ

/-- `rad` is invariant under negation. -/
public lemma rad_neg (z : ℤ) : rad (-z) = rad z := by
  simp [rad, UniqueFactorizationDomain.radical_neg]

/-- `rad` of `z.natAbs` (as an integer) is `rad z`. -/
public lemma rad_natAbs (z : ℤ) : rad ((z.natAbs : ℕ) : ℤ) = rad z := by
  rcases Int.natAbs_eq z with h | h
  · rw [← h]
  · have hz : ((z.natAbs : ℕ) : ℤ) = -z := by omega
    rw [hz, rad_neg]

/-- **Step 1 + radical.**  The Step-1 triple additionally satisfies
`rad (b * c) ∣ rad (x₁ x₂ x₃ x₄)`, which is the note's `R' | R`. -/
public theorem exists_triple_rad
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
      rad ((b * c : ℕ) : ℤ) ∣ rad (x₁ * x₂ * x₃ * x₄) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hcH, hCab, hCac, hCbc, hay, hdiv⟩ :=
    exists_triple x₁ x₂ x₃ x₄ hsum hcop hne hH hy
  refine ⟨a, b, c, ha, hb, hc, habc, hcH, hCab, hCac, hCbc, hay, ?_⟩
  have hprod_ne : x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (Int.natAbs_ne_zero.mpr hne.1) (Int.natAbs_ne_zero.mpr hne.2.1))
        (Int.natAbs_ne_zero.mpr hne.2.2.1))
      (Int.natAbs_ne_zero.mpr hne.2.2.2)
  have hrad := rad_nat_dvd_rad_nat hdiv hprod_ne
  have hnat : ((x₁.natAbs * x₂.natAbs * x₃.natAbs * x₄.natAbs : ℕ) : ℤ) =
      (((x₁ * x₂ * x₃ * x₄).natAbs : ℕ) : ℤ) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  rw [hnat, rad_natAbs] at hrad
  exact hrad

end FourTermABC
