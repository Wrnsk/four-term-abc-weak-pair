module

public import FourTermABC.N5Basic
import Mathlib.Tactic

/-!
  N5Triple.lean

  Stage 2 of the `n = 5` plan (`notes/22_lean_n5_plan.md`): a zero-sum
  triple of integers has one absolute value equal to the sum of the
  other two, and hence produces a natural triple `a + b = c` with
  `c = max (max |x| |y|) |z|`.
-/

namespace FourTermABC

/-- For a zero-sum triple `x + y + z = 0`, one of the three absolute
values is the sum of the other two. -/
public lemma natAbs_eq_add_of_add_eq_zero {x y z : ℤ}
    (h : x + y + z = 0) :
    x.natAbs = y.natAbs + z.natAbs ∨
    y.natAbs = x.natAbs + z.natAbs ∨
    z.natAbs = x.natAbs + y.natAbs := by
  rcases Int.eq_nat_or_neg x with ⟨a, ha | ha⟩ <;>
  rcases Int.eq_nat_or_neg y with ⟨b, hb | hb⟩ <;>
  rcases Int.eq_nat_or_neg z with ⟨c, hc | hc⟩ <;>
  rw [ha, hb, hc] at h ⊢ <;>
  simp only [Int.natAbs_natCast, Int.natAbs_neg] at h ⊢ <;>
  omega

/-- A zero-sum triple of nonzero integers produces a natural triple
`a + b = c` with `c` the maximum of the three absolute values. -/
public theorem exists_abc_of_add_eq_zero {x y z : ℤ}
    (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = max (max x.natAbs y.natAbs) z.natAbs := by
  have hdisj := natAbs_eq_add_of_add_eq_zero h
  rcases hdisj with hx' | hy' | hz'
  · refine ⟨y.natAbs, z.natAbs, x.natAbs, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hy
    · exact Int.natAbs_pos.mpr hz
    · exact Int.natAbs_pos.mpr hx
    · omega
    · omega
  · refine ⟨x.natAbs, z.natAbs, y.natAbs, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hx
    · exact Int.natAbs_pos.mpr hz
    · exact Int.natAbs_pos.mpr hy
    · omega
    · omega
  · refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hx
    · exact Int.natAbs_pos.mpr hy
    · exact Int.natAbs_pos.mpr hz
    · omega
    · omega

/-- Division by `d = gcd z x`: the divided triple is pairwise coprime
and still sums to zero. -/
public theorem exists_coprime_triple
    (z x : ℤ) (hz : z ≠ 0) (hx : x ≠ 0) (hne : z ≠ x) :
    ∃ Z X Y : ℤ,
      Z ≠ 0 ∧ X ≠ 0 ∧ Y ≠ 0 ∧
      -Z + X + Y = 0 ∧
      IsCoprime Z X ∧ IsCoprime Z Y ∧ IsCoprime X Y ∧
      ∃ g : ℕ, 0 < g ∧ z = Z * (g : ℤ) ∧ x = X * (g : ℤ) ∧
        z - x = Y * (g : ℤ) := by
  obtain ⟨g, Z, X, hg, hcop, hz_eq, hx_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left x hz)
  have hZne : Z ≠ 0 := by
    intro hZ
    apply hz
    rw [hz_eq, hZ]
    simp
  have hXne : X ≠ 0 := by
    intro hX
    apply hx
    rw [hx_eq, hX]
    simp
  have hYne : Z - X ≠ 0 := by
    intro hY
    apply hne
    have hZX : Z = X := by omega
    rw [hz_eq, hx_eq, hZX]
  have hcopZX : IsCoprime Z X := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcopZY : IsCoprime Z (Z - X) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : Z.gcd (Z - X) = Z.gcd X := by
      rw [show Z - X = -X + 1 * Z by ring]
      rw [Int.gcd_add_mul_right_right]
      rw [Int.gcd_neg]
    rw [h1, hcop]
  have hcopXY : IsCoprime X (Z - X) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : X.gcd (Z - X) = X.gcd Z := by
      rw [show Z - X = Z + (-1) * X by ring]
      rw [Int.gcd_add_mul_right_right]
    rw [h1, Int.gcd_comm, hcop]
  exact ⟨Z, X, Z - X, hZne, hXne, hYne, by ring,
    hcopZX, hcopZY, hcopXY, g, hg, hz_eq, hx_eq, by
      rw [hz_eq, hx_eq]
      ring⟩

end FourTermABC
