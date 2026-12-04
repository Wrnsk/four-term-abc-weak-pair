module

public import FourTermABC.ConditionalSingleton
import Mathlib.Tactic

/-!
  ConditionalN5.lean

  Step-5 interfaces for the conditional `n = 5` theorem.

  `conditional_n5_of_abc` is the simplified case `H ≤ c`.
  `conditional_n5_log` is the actual log return from `H ≤ c*d` and
  `d ≤ H^{1-η}`.  Both assume `(W)` and `rad(a*b*c) ≤ R`; neither
  states the intended `R'' ≤ C₀ R` theorem, nor the comparison with
  the five-term data.

  `conditional_n5_log_compare` accepts an *arbitrary* comparison
  `F R' ≤ c1 * F R`.  For the current quadratic hypothesis H1_2
  (`R_bc^+ ≤ C R²`) one takes `R'` with `rad(a*b*c) ≤ R'` and
  `c1 = C₂(C)` from `notes/39_F_quadratic_comparison.md`.  The paper
  proof of `F(C R²) ≤ C₂(C)F(R)` is not yet formalized; this file only
  provides the conditional interface.
-/

namespace FourTermABC

/-- Simplified conditional bound with explicit `(W)` and `H ≤ c`
(the `d = 1` case of the log return). -/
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

/-- Full `n = 5` log return: if `H ≤ c * d` and `d ≤ H^{1-η}`, then
the triple bound for `c` gives `log H ≤ exp(C F R)`. -/
public theorem conditional_n5_log
    (a b c H d R : ℕ) {τ η : ℝ}
    (hτ : 0 < τ) (hη0 : 0 < η) (hη1 : η < 1)
    (hR2 : 2 ≤ R)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hH : 0 < H) (hd : 0 < d)
    (hHcd : H ≤ c * d)
    (hdsmall : (d : ℝ) ≤ (H : ℝ) ^ (1 - η))
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((a * b * c : ℕ) : ℤ) ≤ R) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  have hc1 : 1 < c := by omega
  obtain ⟨C, hC, hbound⟩ :=
    conditional_triple_bound_rad a b c R hτ hR2 ha hb hc hc1
      hcop_ab hcop_ac hcop_bc hab hW hrad
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hcpos : (0 : ℝ) < (c : ℝ) := by
    exact_mod_cast (lt_trans zero_lt_one hc1)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hHle : (H : ℝ) ≤ ((c * d : ℕ) : ℝ) := by exact_mod_cast hHcd
  have hlogH_le : Real.log (H : ℝ) ≤ Real.log (((c * d : ℕ) : ℝ)) :=
    Real.log_le_log hHpos hHle
  have hlog_cd : Real.log (((c * d : ℕ) : ℝ)) =
      Real.log (c : ℝ) + Real.log (d : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hcpos) (ne_of_gt hdpos)]
  have hlog_d : Real.log (d : ℝ) ≤ (1 - η) * Real.log (H : ℝ) := by
    calc
      Real.log (d : ℝ) ≤ Real.log ((H : ℝ) ^ (1 - η)) :=
        Real.log_le_log hdpos hdsmall
      _ = (1 - η) * Real.log (H : ℝ) := Real.log_rpow hHpos (1 - η)
  have hlogH_le' : Real.log (H : ℝ) ≤
      Real.exp (C * F (R : ℝ)) + (1 - η) * Real.log (H : ℝ) := by
    calc
      Real.log (H : ℝ) ≤ Real.log (((c * d : ℕ) : ℝ)) := hlogH_le
      _ = Real.log (c : ℝ) + Real.log (d : ℝ) := hlog_cd
      _ ≤ Real.exp (C * F (R : ℝ)) + (1 - η) * Real.log (H : ℝ) :=
        add_le_add hbound hlog_d
  have hη_logH : η * Real.log (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) := by
    nlinarith [hlogH_le']
  have hlogH_bound : Real.log (H : ℝ) ≤
      (1 / η) * Real.exp (C * F (R : ℝ)) := by
    rw [show (1 / η) * Real.exp (C * F (R : ℝ)) =
      Real.exp (C * F (R : ℝ)) / η by ring]
    rw [le_div_iff₀ hη0]
    nlinarith [hη_logH, hη0]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg : 0 ≤ -Real.log η := by
    have hle : Real.log η ≤ 0 := Real.log_nonpos hη0.le hη1.le
    linarith
  let C' : ℝ := C + (-Real.log η) / Real.log 2
  have hC'pos : 0 < C' := by
    have hcoef : 0 ≤ (-Real.log η) / Real.log 2 :=
      div_nonneg hneg (le_of_lt hlog2pos)
    dsimp [C']
    linarith
  have hF_lower : Real.log 2 ≤ F (R : ℝ) :=
    F_lower (by exact_mod_cast hR2)
  have hexp_le : (1 / η) * Real.exp (C * F (R : ℝ)) ≤
      Real.exp (C' * F (R : ℝ)) := by
    have hηinv : (1 / η) = Real.exp (-Real.log η) := by
      rw [Real.exp_neg, Real.exp_log hη0]
      rw [one_div]
    rw [hηinv, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [C']
    have hcoef : 0 ≤ (-Real.log η) / Real.log 2 :=
      div_nonneg hneg (le_of_lt hlog2pos)
    have h1 : -Real.log η ≤
        ((-Real.log η) / Real.log 2) * F (R : ℝ) := by
      calc
        -Real.log η = ((-Real.log η) / Real.log 2) * Real.log 2 := by
          field_simp [ne_of_gt hlog2pos]
        _ ≤ ((-Real.log η) / Real.log 2) * F (R : ℝ) :=
          mul_le_mul_of_nonneg_left hF_lower hcoef
    calc
      -Real.log η + C * F (R : ℝ)
          = C * F (R : ℝ) + (-Real.log η) := by ring
      _ ≤ C * F (R : ℝ) + ((-Real.log η) / Real.log 2) * F (R : ℝ) := by
        linarith [h1]
      _ = (C + (-Real.log η) / Real.log 2) * F (R : ℝ) := by ring
  exact ⟨C', hC'pos, le_trans hlogH_bound hexp_le⟩

/-- Log return with an explicit `C₀`-comparison hypothesis: the triple
radical is bounded by `R'`, and `F R' ≤ c1 * F R` for an arbitrary
constant `c1 > 0`.  This is the `R'' ≤ C₀ R` interface with the
compactness comparison left as an explicit hypothesis; `c1` may be
`C₁(C₀)`, not necessarily the global `C1`. -/
public theorem conditional_n5_log_compare
    (a b c H d R R' : ℕ) {τ η : ℝ}
    (hτ : 0 < τ) (hη0 : 0 < η) (hη1 : η < 1)
    (_hR2 : 2 ≤ R) (hR'2 : 2 ≤ R')
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hH : 0 < H) (hd : 0 < d)
    (hHcd : H ≤ c * d)
    (hdsmall : (d : ℝ) ≤ (H : ℝ) ^ (1 - η))
    (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c)
    (hab : a + b = c)
    (hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))))
    (hrad : rad ((a * b * c : ℕ) : ℤ) ≤ R')
    (c1 : ℝ) (hc1 : 0 < c1)
    (hF : F (R' : ℝ) ≤ c1 * F (R : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    conditional_n5_log a b c H d R' hτ hη0 hη1 hR'2
      ha hb hc hH hd hHcd hdsmall
      hcop_ab hcop_ac hcop_bc hab hW hrad
  refine ⟨C * c1, mul_pos hC hc1, ?_⟩
  have hexp : Real.exp (C * F (R' : ℝ)) ≤
      Real.exp ((C * c1) * F (R : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ C := le_of_lt hC
    have h2 : C * F (R' : ℝ) ≤ C * (c1 * F (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hF h1
    nlinarith [h2]
  exact le_trans hbound hexp

end FourTermABC
