module

public import FourTermABC.N5Uniform
public import FourTermABC.ConditionalTripleUniform

/-!
  N5ZeroPair.lean

  Conditional `z=0` case.  The auxiliary triple `(1,H,H+1)` is
  pairwise coprime, and Theorem 2.2 (through the uniform triple bound)
  gives `log(H+1) <= exp(C F(R'))` with `R' = rad(H(H+1))`.  The
  H1_0_2 inequality `R' <= C0 R^2` and monotonicity of `F` then give
  the bound in terms of `R`.

  This is a reduced auxiliary-triple statement, not a full five-term
  wrapper: `R` is the ambient radical and H1_0_2 is an input.
-/

namespace FourTermABC

/-- Conditional `z=0` bound, in auxiliary-triple form. -/
public theorem conditional_n5_zero_pair
    (H R R' : ℕ) {τ C0 : ℝ}
    (hτ0 : 0 < τ) (_hτ1 : τ < 1)
    (hH : 2 ≤ H) (hR2 : 2 ≤ R) (hC0 : 1 ≤ C0)
    (hW : (1 : ℝ) ≤
      ((H + 1 : ℕ) : ℝ) / Real.exp (Wexp τ ((H + 1 : ℕ) : ℝ)))
    (hR'2 : 2 ≤ R')
    (hR'le : (R' : ℝ) ≤ C0 * (R : ℝ) ^ 2)
    (hrad : rad (((H * (H + 1) : ℕ) : ℤ)) ≤ R') :
    ∃ C : ℝ, 0 < C ∧
      Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  obtain ⟨Ctriple, hCtriple, hbound⟩ :=
    conditional_triple_bound_uniform (τ := τ) hτ0
  have hcop_1H : Nat.Coprime 1 H := Nat.coprime_one_left H
  have hcop_1H1 : Nat.Coprime 1 (H + 1) := Nat.coprime_one_left (H + 1)
  have hcop_HH1 : Nat.Coprime H (H + 1) := by simp
  have hW' : ((1 : ℕ) : ℝ) ≤
      ((H + 1 : ℕ) : ℝ) /
        Real.exp ((Real.log ((H + 1 : ℕ) : ℝ)) ^ τ *
          Real.sqrt (logStar 2 ((H + 1 : ℕ) : ℝ))) := by
    simpa [Wexp] using hW
  have hlogc : Real.log ((H + 1 : ℕ) : ℝ) ≤
      Real.exp (Ctriple * F (R' : ℝ)) :=
    hbound 1 H (H + 1) R' (by norm_num) (by omega) (by omega)
      (by omega) hcop_1H hcop_1H1 hcop_HH1 (by omega) hW' hrad
  have hR2real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2real : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'2
  have hF1 : F (R' : ℝ) ≤ C1 * F (C0 * (R : ℝ) ^ 2) :=
    F_comparison hR'2real hR'le
  have hF2 : F (C0 * (R : ℝ) ^ 2) ≤ C2 C0 * F (R : ℝ) :=
    F_quadratic_comparison hC0 hR2real
  have hFcomp : F (R' : ℝ) ≤ (C1 * C2 C0) * F (R : ℝ) := by
    calc
      F (R' : ℝ) ≤ C1 * F (C0 * (R : ℝ) ^ 2) := hF1
      _ ≤ C1 * (C2 C0 * F (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hF2 (le_of_lt C1_pos)
      _ = (C1 * C2 C0) * F (R : ℝ) := by ring
  have hlogH : Real.log (H : ℝ) ≤ Real.log ((H + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_succ H
  refine ⟨Ctriple * (C1 * C2 C0), ?_, ?_⟩
  · exact mul_pos hCtriple (mul_pos C1_pos (C2_pos hC0))
  · calc
      Real.log (H : ℝ) ≤ Real.log ((H + 1 : ℕ) : ℝ) := hlogH
      _ ≤ Real.exp (Ctriple * F (R' : ℝ)) := hlogc
      _ ≤ Real.exp ((Ctriple * (C1 * C2 C0)) * F (R : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hFcomp (le_of_lt hCtriple)
        nlinarith

end FourTermABC
