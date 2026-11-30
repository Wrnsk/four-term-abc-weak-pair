module

public import FourTermABC.Comparison
public import FourTermABC.Radical
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

/-!
  Assembly.lean

  Helper lemmas for the final assembly of `(★)`:

  - `rad_pos`: `rad z > 0`;
  - `two_le_rad_of_two_le`: `2 ≤ rad (m : ℤ)` when `2 ≤ m`;
  - `logStar_three_eq_log_of_C0_le`: on `c ≥ C0`,
    `log (log_2^* c) = log_3^* c`.

  The final theorem itself is not yet assembled here.
-/

namespace FourTermABC

public lemma rad_pos (z : ℤ) : 0 < rad z := by
  unfold rad
  exact Int.natAbs_pos.mpr (ne_of_gt (Int.radical_pos z))

public lemma two_le_rad_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ rad ((m : ℕ) : ℤ) := by
  unfold rad
  have hZ : 2 ≤ UniqueFactorizationMonoid.radical ((m : ℕ) : ℤ) :=
    (Int.two_le_radical_iff).mpr (by exact_mod_cast hm)
  have hpos : 0 ≤ UniqueFactorizationMonoid.radical ((m : ℕ) : ℤ) :=
    le_of_lt (Int.radical_pos _)
  have hZ' : (2 : ℤ) ≤
      ((UniqueFactorizationMonoid.radical ((m : ℕ) : ℤ)).natAbs : ℤ) := by
    rwa [Int.natAbs_of_nonneg hpos]
  exact_mod_cast hZ'

public lemma logStar_three_eq_log_of_C0_le {c : ℝ} (hc : C0 ≤ c) :
    Real.log (logStar 2 c) = logStar 3 c := by
  have hlogc_ge : Real.exp (Real.exp 1) ≤ Real.log c := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (Real.exp 1))) hc
    simpa [C0_def] using h
  have hloglog_ge : Real.exp 1 ≤ Real.log (Real.log c) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlogc_ge
    simpa using h
  have h1 : 1 ≤ Real.log (Real.log c) := by
    have hone : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
    exact le_trans hone hloglog_ge
  have h2 : 1 ≤ Real.log (Real.log (Real.log c)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hloglog_ge
    simpa using h
  exact (logStar_three_eq_log_logStar_two (t := c) h1 h2).symm

end FourTermABC
