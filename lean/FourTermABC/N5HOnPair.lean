module

public import FourTermABC.ConditionalTripleUniform
public import FourTermABC.N5W
public import FourTermABC.N5UniformTuple
public import FourTermABC.N5Triple

/-!
  N5HOnPair.lean

  Reduced `H`-on-pair orientation.  From
  `z + x₄ + x₅ = 0`, `|x₄| = H`, and the sign analysis one gets
  `|z| + |x₅| = |x₄|`; the tuple reduces to a pairwise coprime triple
  `(a,b,c)=(|z|,|x₅|,|x₄|)` with `a+b=c=H` and
  `rad(bc) = rad(x₄x₅) | R`.  No H1_2 is needed in this orientation.

  The sign analysis is isolated in the hypothesis `hadd`; the
  arithmetic reduction from the five-term tuple is not formalized here.
-/

namespace FourTermABC

/-- From `z+x₄+x₅=0`, `|z|<|x₄|`, `|x₅|≤|x₄|` and `z≠0`, the
middle term is the sum of the other two absolute values. -/
public lemma natAbs_add_eq_of_sum_zero
    {z x₄ x₅ : ℤ} (hsum : z + x₄ + x₅ = 0) (hz : z ≠ 0)
    (hlt : z.natAbs < x₄.natAbs) (hle : x₅.natAbs ≤ x₄.natAbs) :
    z.natAbs + x₅.natAbs = x₄.natAbs := by
  rcases natAbs_eq_add_of_add_eq_zero hsum with h | h | h
  · omega
  · omega
  · exfalso
    have hz0 : z.natAbs = 0 := by omega
    exact hz (Int.natAbs_eq_zero.mp hz0)

/-- Conditional `H`-on-pair bound, in reduced-triple form. -/
public theorem conditional_n5_h_on_pair
    (z x₄ x₅ : ℤ) (H R : ℕ) {τ : ℝ}
    (hτ0 : 0 < τ) (_hτ1 : τ < 1)
    (hH : x₄.natAbs = H) (hH1 : 1 < H)
    (hz : z ≠ 0) (hx₅ : x₅ ≠ 0)
    (hsum : z + x₄ + x₅ = 0)
    (hle : x₅.natAbs ≤ x₄.natAbs)
    (hcop_zx₄ : Nat.Coprime z.natAbs x₄.natAbs)
    (hcop_zx₅ : Nat.Coprime z.natAbs x₅.natAbs)
    (hcop_x₄x₅ : Nat.Coprime x₄.natAbs x₅.natAbs)
    (hW : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hrad : rad (x₄ * x₅) ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := conditional_triple_bound_uniform (τ := τ) hτ0
  have hlt : z.natAbs < x₄.natAbs := by
    rw [hH]
    exact small_lt_H_of_small (Int.natAbs_ne_zero.mpr hz) hH1 hW
  have hadd : z.natAbs + x₅.natAbs = x₄.natAbs :=
    natAbs_add_eq_of_sum_zero hsum hz hlt hle
  have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hx₅pos : 0 < x₅.natAbs := Int.natAbs_pos.mpr hx₅
  have hx₄pos : 0 < x₄.natAbs := by
    rw [hH]
    exact lt_trans zero_lt_one hH1
  have hW' : (z.natAbs : ℝ) ≤
      (x₄.natAbs : ℝ) / Real.exp (Wexp τ (x₄.natAbs : ℝ)) := by
    simpa [hH] using hW
  have hrad' : rad ((x₅.natAbs * x₄.natAbs : ℕ) : ℤ) ≤ R := by
    have h : rad ((x₅.natAbs * x₄.natAbs : ℕ) : ℤ) = rad (x₅ * x₄) := by
      rw [← Int.natAbs_mul, rad_natAbs]
    rw [h, mul_comm]
    exact hrad
  have hlog := hbound z.natAbs x₅.natAbs x₄.natAbs R
    hzpos hx₅pos hx₄pos (by rw [hH]; exact hH1)
    hcop_zx₅ hcop_zx₄ (hcop_x₄x₅.symm)
    hadd hW' hrad'
  refine ⟨C, hC, ?_⟩
  simpa [hH] using hlog

end FourTermABC
