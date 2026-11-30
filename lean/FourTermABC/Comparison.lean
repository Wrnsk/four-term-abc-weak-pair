module

public import FourTermABC.Step5
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
  Comparison.lean

  Step 5(iv) of note 04, with explicit constants instead of the
  compactness/min-max argument:

  - `F(u) ≥ log 2` for `u ≥ 2`;
  - `F(u) ≤ exp(exp 1)` for `2 ≤ u ≤ C0`;
  - `F(R') ≤ C1 · F(R)` for `2 ≤ R' ≤ R`, where
    `C1 = exp(exp 1) / log 2`.

  This is a legitimate (coarse) replacement for the constants
  `c_0, M_0, C_1` of the note.
-/

open Filter
open scoped Topology

namespace FourTermABC

/-- If `|x| ≤ e`, then `log x ≤ 1`.  Handles Mathlib's convention
`Real.log x = log |x|`. -/
public lemma log_le_one_of_abs_le_exp_one {x : ℝ} (hx : |x| ≤ Real.exp 1) :
    Real.log x ≤ 1 := by
  rw [← Real.log_abs x]
  rcases eq_or_lt_of_le (abs_nonneg x) with h | h
  · rw [← h, Real.log_zero]
    norm_num
  · have h' := Real.log_le_log h hx
    simpa using h'

/-- `log_2^* u ≤ max 1 (log u)` for `u ≥ 2`. -/
public lemma logStar_two_le_max_one_log {u : ℝ} (hu : 2 ≤ u) :
    logStar 2 u ≤ max 1 (Real.log u) := by
  rw [logStar_two]
  apply max_le
  · have hlogu_pos : 0 < Real.log u :=
      Real.log_pos (lt_of_lt_of_le one_lt_two hu)
    rcases le_total (Real.log u) 1 with h | h
    · have hloglog_nonpos : Real.log (Real.log u) ≤ 0 :=
        Real.log_nonpos (le_of_lt hlogu_pos) h
      exact le_trans hloglog_nonpos
        (le_trans zero_le_one (le_max_left 1 (Real.log u)))
    · exact le_trans (Real.log_le_self (le_of_lt hlogu_pos)) (le_max_right _ _)
  · exact le_max_left _ _

/-- `log 2 ≤ log u / max 1 (log u)` for `u ≥ 2`. -/
public lemma div_max_ge_log_two {u : ℝ} (hu : 2 ≤ u) :
    Real.log 2 ≤ Real.log u / max 1 (Real.log u) := by
  have hu1 : 1 < u := lt_of_lt_of_le one_lt_two hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hlogu_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h := Real.log_lt_log zero_lt_two Real.exp_one_gt_two
    simpa using h
  rcases le_total (Real.log u) 1 with h | h
  · rw [max_eq_left h]
    simpa using hlogu_ge
  · rw [max_eq_right h, div_self (ne_of_gt hlogu_pos)]
    exact le_of_lt hlog2_lt_one

/-- Lower bound: `F(u) ≥ log 2` for `u ≥ 2`. -/
public lemma F_lower {u : ℝ} (hu : 2 ≤ u) : Real.log 2 ≤ F u := by
  have hu1 : 1 < u := lt_of_lt_of_le one_lt_two hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hlogu_nonneg : 0 ≤ Real.log u := le_of_lt hlogu_pos
  have hL : 0 < logStar 2 u := logStar_pos 2 u
  have h2 : logStar 2 u ≤ max 1 (Real.log u) := logStar_two_le_max_one_log hu
  have h3 : 1 ≤ logStar 3 u := one_le_logStar 3 u
  have hrec : 1 / max 1 (Real.log u) ≤ logStar 3 u / logStar 2 u := by
    calc
      1 / max 1 (Real.log u) ≤ 1 / logStar 2 u :=
        one_div_le_one_div_of_le hL h2
      _ ≤ logStar 3 u / logStar 2 u :=
        div_le_div_of_nonneg_right h3 (le_of_lt hL)
  have hstep : Real.log u / max 1 (Real.log u) ≤
      (logStar 3 u / logStar 2 u) * Real.log u := by
    calc
      Real.log u / max 1 (Real.log u) =
          (1 / max 1 (Real.log u)) * Real.log u := by ring
      _ ≤ (logStar 3 u / logStar 2 u) * Real.log u :=
        mul_le_mul_of_nonneg_right hrec hlogu_nonneg
  rw [F_def]
  exact le_trans (div_max_ge_log_two hu) hstep

/-- On `2 ≤ u ≤ C0`, all truncations are inactive: `log_3^*(u) = 1`. -/
public lemma logStar_three_eq_one_of_le_C0 {u : ℝ} (h2 : 2 ≤ u) (hu : u ≤ C0) :
    logStar 3 u = 1 := by
  have hlogu_pos : 0 < Real.log u :=
    Real.log_pos (lt_of_lt_of_le one_lt_two h2)
  have hlogu_le : Real.log u ≤ Real.exp (Real.exp 1) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_two h2) hu
    simpa [C0_def] using h
  have hloglog_le : Real.log (Real.log u) ≤ Real.exp 1 := by
    have h := Real.log_le_log hlogu_pos hlogu_le
    simpa using h
  have hloglog_ge : -Real.exp 1 ≤ Real.log (Real.log u) := by
    have hlog2u : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two h2
    have hloglog_ge2 : Real.log (Real.log 2) ≤ Real.log (Real.log u) :=
      Real.log_le_log (Real.log_pos one_lt_two) hlog2u
    have h_exp_neg_lt_log2 : Real.exp (-1) < Real.log 2 := by
      have h1 := Real.exp_neg_one_lt_d9
      have h2' := Real.log_two_gt_d9
      linarith
    have h_neg_one_lt : -1 < Real.log (Real.log 2) := by
      have h := Real.log_lt_log (Real.exp_pos (-1)) h_exp_neg_lt_log2
      simpa using h
    have h_neg_exp_lt_neg_one : -Real.exp 1 < -1 :=
      neg_lt_neg (Real.one_lt_exp_iff.mpr zero_lt_one)
    exact le_of_lt
      (lt_of_lt_of_le (lt_trans h_neg_exp_lt_neg_one h_neg_one_lt) hloglog_ge2)
  have habs : |Real.log (Real.log u)| ≤ Real.exp 1 :=
    abs_le.mpr ⟨hloglog_ge, hloglog_le⟩
  have h3 : Real.log (Real.log (Real.log u)) ≤ 1 :=
    log_le_one_of_abs_le_exp_one habs
  have h3' : Nat.iterate Real.log 3 u ≤ 1 := by
    simpa [Function.iterate_succ_apply'] using h3
  exact logStar_eq_one_of_le_one h3'

/-- Upper bound: `F(u) ≤ exp(exp 1)` for `2 ≤ u ≤ C0`. -/
public lemma F_upper {u : ℝ} (h2 : 2 ≤ u) (hu : u ≤ C0) :
    F u ≤ Real.exp (Real.exp 1) := by
  have hlogu_pos : 0 < Real.log u :=
    Real.log_pos (lt_of_lt_of_le one_lt_two h2)
  have hlogu_le : Real.log u ≤ Real.exp (Real.exp 1) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_two h2) hu
    simpa [C0_def] using h
  have h3 : logStar 3 u = 1 := logStar_three_eq_one_of_le_C0 h2 hu
  have hL : 1 ≤ logStar 2 u := one_le_logStar 2 u
  have hrec : 1 / logStar 2 u ≤ 1 := by
    rw [div_le_iff₀ (logStar_pos 2 u)]
    simpa only [one_mul] using hL
  rw [F_def, h3]
  calc
    (1 / logStar 2 u) * Real.log u ≤ 1 * Real.log u :=
      mul_le_mul_of_nonneg_right hrec (le_of_lt hlogu_pos)
    _ = Real.log u := one_mul _
    _ ≤ Real.exp (Real.exp 1) := hlogu_le

/-- Explicit comparison constant: `C1 = exp(exp 1) / log 2`. -/
public noncomputable def C1 : ℝ := Real.exp (Real.exp 1) / Real.log 2

public lemma C1_pos : 0 < C1 := by
  unfold C1
  exact div_pos (Real.exp_pos _) (Real.log_pos one_lt_two)

public lemma one_le_C1 : 1 ≤ C1 := by
  unfold C1
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h := Real.log_lt_log zero_lt_two Real.exp_one_gt_two
    simpa using h
  have hMge : 1 ≤ Real.exp (Real.exp 1) :=
    (Real.one_le_exp_iff).2 (le_of_lt (Real.exp_pos 1))
  nlinarith

/-- Step 5(iv): `F(R') ≤ C1 · F(R)` for `2 ≤ R' ≤ R`. -/
public lemma F_comparison {R' R : ℝ} (hR' : 2 ≤ R') (hR'R : R' ≤ R) :
    F R' ≤ C1 * F R := by
  have hR : 2 ≤ R := le_trans hR' hR'R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hFR_pos : 0 < F R := lt_of_lt_of_le hlog2_pos (F_lower hR)
  have hC1pos : 0 < C1 := C1_pos
  have hC1ge : 1 ≤ C1 := one_le_C1
  have hC1log : C1 * Real.log 2 = Real.exp (Real.exp 1) := by
    unfold C1
    field_simp [ne_of_gt hlog2_pos]
  rcases lt_or_ge R C0 with hRlt | hRge
  · have hR'0 : R' < C0 := lt_of_le_of_lt hR'R hRlt
    have hupper : F R' ≤ Real.exp (Real.exp 1) :=
      F_upper hR' (le_of_lt hR'0)
    have hlower : Real.log 2 ≤ F R := F_lower hR
    calc
      F R' ≤ Real.exp (Real.exp 1) := hupper
      _ = C1 * Real.log 2 := hC1log.symm
      _ ≤ C1 * F R := mul_le_mul_of_nonneg_left hlower (le_of_lt hC1pos)
  · rcases lt_or_ge R' C0 with hR'lt | hR'ge
    · have hupper : F R' ≤ Real.exp (Real.exp 1) :=
        F_upper hR' (le_of_lt hR'lt)
      have hlower : Real.log 2 ≤ F R := F_lower hR
      calc
        F R' ≤ Real.exp (Real.exp 1) := hupper
        _ = C1 * Real.log 2 := hC1log.symm
        _ ≤ C1 * F R := mul_le_mul_of_nonneg_left hlower (le_of_lt hC1pos)
    · rcases lt_or_eq_of_le hR'R with hlt | heq
      · have hmono : F R' < F R := strictMonoOn_F hR'ge hRge hlt
        calc
          F R' ≤ F R := le_of_lt hmono
          _ ≤ C1 * F R := by nlinarith [hC1ge, hFR_pos]
      · rw [heq]
        nlinarith [hC1ge, hFR_pos]

end FourTermABC
