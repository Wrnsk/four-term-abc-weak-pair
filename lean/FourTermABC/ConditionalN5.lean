module

public import FourTermABC.ConditionalSingleton
import Mathlib.Tactic

/-!
  ConditionalN5.lean

  The final interface of the conditional `n = 5` theorem: given the
  pairwise coprime triple `a + b = c` with `(W)`, the radical bound
  `rad(a*b*c) ≤ R`, and `H ≤ c`, conclude
  `log H ≤ exp(C F R)`.

  The remaining `n = 5` work is to derive `H ≤ c` and `(W)` from the
  original five-term data (`notes/22_lean_n5_plan.md`, Stage 5b).
-/

namespace FourTermABC

/-- Conditional `n = 5` bound with explicit `(W)` and `H ≤ c`. -/
public theorem conditional_n5_of_abc
    (a b c H R : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hR2 : 2 ≤ R)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hH : 0 < H) (hHc : H ≤ c)
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((a * b * c : ℕ) : ℤ) ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
  have hc1 : 1 < c := by omega
  obtain ⟨C, hC, hbound⟩ :=
    conditional_triple_bound_rad a b c R hτ hR2 ha hb hc hc1
      hcop_ab hcop_ac hcop_bc hab hW hrad
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHle : (H : ℝ) ≤ (c : ℝ) := by exact_mod_cast hHc
  have hlog_le : Real.log (H : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log hHpos hHle
  exact ⟨C, hC, le_trans hlog_le hbound⟩

end FourTermABC
