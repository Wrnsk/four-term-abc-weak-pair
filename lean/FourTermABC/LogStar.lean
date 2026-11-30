module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
  LogStar.lean

  The truncated iterated logarithm `log_k^*` from note 01:
  `log_k^*(t) = max (log_k t, 1)`, with the convention that an undefined
  iterated logarithm is replaced by `1`.

  Mathlib's `Real.log` is `0` on non-positive inputs, so the `max ... 1`
  implements the paper's truncation convention: once an inner iterate is
  non-positive, the next `Real.log` is `0`, and the maximum is `1`.
-/

namespace FourTermABC

/-- `log_k^*(t) = max (log_k t, 1)`, with undefined iterates treated as `1`
via Mathlib's junk value `Real.log x = 0` for `x ≤ 0`. -/
public noncomputable def logStar (k : ℕ) (t : ℝ) : ℝ :=
  max (Nat.iterate Real.log k t) 1

@[simp] public lemma logStar_zero (t : ℝ) : logStar 0 t = max t 1 := by
  simp [logStar]

@[simp] public lemma logStar_one (t : ℝ) :
    logStar 1 t = max (Real.log t) 1 := by
  simp [logStar]

@[simp] public lemma logStar_two (t : ℝ) :
    logStar 2 t = max (Real.log (Real.log t)) 1 := by
  simp [logStar]

@[simp] public lemma logStar_three (t : ℝ) :
    logStar 3 t = max (Real.log (Real.log (Real.log t))) 1 := by
  simp [logStar]

public lemma one_le_logStar (k : ℕ) (t : ℝ) : 1 ≤ logStar k t :=
  le_max_right _ _

public lemma logStar_pos (k : ℕ) (t : ℝ) : 0 < logStar k t :=
  lt_of_lt_of_le zero_lt_one (one_le_logStar k t)

public lemma logStar_eq_one_of_le_one {k : ℕ} {t : ℝ}
    (h : Nat.iterate Real.log k t ≤ 1) : logStar k t = 1 :=
  max_eq_right h

public lemma logStar_eq_of_one_le {k : ℕ} {t : ℝ}
    (h : 1 ≤ Nat.iterate Real.log k t) :
    logStar k t = Nat.iterate Real.log k t :=
  max_eq_left h

public lemma logStar_succ_eq_log {k : ℕ} {t : ℝ}
    (hk : 1 ≤ Nat.iterate Real.log k t)
    (hk1 : 1 ≤ Nat.iterate Real.log (k + 1) t) :
    logStar (k + 1) t = Real.log (logStar k t) := by
  rw [logStar_eq_of_one_le hk1, logStar_eq_of_one_le hk,
    Function.iterate_succ_apply']

public lemma logStar_three_eq_log_logStar_two {t : ℝ}
    (h2 : 1 ≤ Real.log (Real.log t))
    (h3 : 1 ≤ Real.log (Real.log (Real.log t))) :
    logStar 3 t = Real.log (logStar 2 t) := by
  rw [logStar_two, max_eq_left h2, logStar_three, max_eq_left h3]

end FourTermABC
