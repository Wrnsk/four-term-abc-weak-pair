module

public import FourTermABC.ConditionalTripleUniform
public import FourTermABC.N5W
public import Mathlib.RingTheory.Int.Basic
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
    {τ : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z x₄ x₅ : ℤ) (H R : ℕ),
        x₄.natAbs = H → 1 < H →
        z ≠ 0 → x₅ ≠ 0 →
        z + x₄ + x₅ = 0 →
        x₅.natAbs ≤ x₄.natAbs →
        Nat.Coprime z.natAbs x₄.natAbs →
        Nat.Coprime z.natAbs x₅.natAbs →
        Nat.Coprime x₄.natAbs x₅.natAbs →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        rad (x₄ * x₅) ≤ R →
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := conditional_triple_bound_uniform (τ := τ) hτ0
  refine ⟨C, hC, ?_⟩
  intro z x₄ x₅ H R hH hH1 hz hx₅ hsum hle hcop_zx₄ hcop_zx₅
    hcop_x₄x₅ hW hrad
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
  simpa [hH] using hlog

/-- Five-term wrapper for the `H`-on-pair orientation. -/
public theorem conditional_n5_h_on_pair_tuple
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H R : ℕ),
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        x₃.natAbs = H → 1 < H →
        x₄.natAbs ≤ x₃.natAbs →
        z ≠ 0 →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        rad (x₃ * x₄) ≤ R →
        Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := conditional_n5_h_on_pair hτ0 hτ1
  refine ⟨C, hC, ?_⟩
  intro x₀ x₁ x₂ x₃ x₄ z H R hsum hpair hzdef hH hH1 hle hz hW hrad
  have hpair' : IsCoprime x₀ x₁ ∧ IsCoprime x₀ x₂ ∧
      IsCoprime x₀ x₃ ∧ IsCoprime x₀ x₄ ∧ IsCoprime x₁ x₂ ∧
      IsCoprime x₁ x₃ ∧ IsCoprime x₁ x₄ ∧ IsCoprime x₂ x₃ ∧
      IsCoprime x₂ x₄ ∧ IsCoprime x₃ x₄ := by
    simpa [PairwiseCoprime5] using hpair
  rcases hpair' with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  have hsum' : z + x₃ + x₄ = 0 := by
    rw [hzdef]
    linarith
  have hcop_x₃x₄ : IsCoprime x₃ x₄ := h34
  have hx₄ : x₄ ≠ 0 := by
    intro hx
    have hcop0 : IsCoprime x₃ 0 := by simpa [hx] using hcop_x₃x₄
    have hnat : Nat.Coprime x₃.natAbs 0 :=
      Int.isCoprime_iff_nat_coprime.mp hcop0
    have h1 : x₃.natAbs = 1 := by simpa using hnat
    omega
  have hcop_zx₃ : IsCoprime z x₃ := by
    have hsum_cop : IsCoprime (x₄ + x₃) x₃ := by
      simpa using hcop_x₃x₄.symm.add_mul_left_left (1 : ℤ)
    have hz_eq : z = -(x₄ + x₃) := by linarith
    have : IsCoprime (-z) x₃ := by simpa [hz_eq] using hsum_cop
    simpa using this.neg_left
  have hcop_zx₄ : IsCoprime z x₄ := by
    have hsum_cop : IsCoprime (x₃ + x₄) x₄ := by
      simpa using hcop_x₃x₄.add_mul_left_left (1 : ℤ)
    have hz_eq : z = -(x₃ + x₄) := by linarith
    have : IsCoprime (-z) x₄ := by simpa [hz_eq] using hsum_cop
    simpa using this.neg_left
  exact hbound z x₃ x₄ H R hH hH1 hz hx₄ hsum' hle
    (Int.isCoprime_iff_nat_coprime.mp hcop_zx₃)
    (Int.isCoprime_iff_nat_coprime.mp hcop_zx₄)
    (Int.isCoprime_iff_nat_coprime.mp hcop_x₃x₄)
    hW hrad

end FourTermABC
