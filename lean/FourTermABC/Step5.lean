module

public import FourTermABC.Absorption
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
  Step5.lean

  Step 5 of note 04: the function
  `F(u) = (log_3^* u / log_2^* u) · log u`
  is strictly increasing on `[C0, ∞)`, where `C0 = exp(exp(exp 1))` is
  large enough that all truncations are inactive.

  The proof goes through `g(t) = t · log log t / log t`: on `[C0, ∞)`,
  `F(u) = g(log u)`, and `g` is strictly increasing on `(1, ∞)` because
  `g'(t) = (log log t · (log t − 1) + 1) / (log t)^2 > 0`.

  The comparison `F(R') ≤ C_1 F(R)` for `2 ≤ R' ≤ R` (compactness on
  `[2, C0]`) is not yet formalized.
-/

open Filter
open scoped Topology

namespace FourTermABC

/-- The derivative of `g(t) = t · log log t / log t` on `t > 1`. -/
public lemma deriv_g (t : ℝ) (ht : 1 < t) :
    deriv (fun s : ℝ => s * Real.log (Real.log s) / Real.log s) t =
      (Real.log (Real.log t) * (Real.log t - 1) + 1) / (Real.log t) ^ 2 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hnum : deriv (fun s : ℝ => s * Real.log (Real.log s)) t =
      Real.log (Real.log t) + 1 / Real.log t := by
    change deriv ((fun s : ℝ => s) * (fun s : ℝ => Real.log (Real.log s))) t = _
    rw [deriv_mul (by fun_prop) (by fun_prop)]
    simp [Real.deriv_log_log_apply]
    field_simp [ht0, hlog]
  change deriv ((fun s : ℝ => s * Real.log (Real.log s)) / Real.log) t =
    (Real.log (Real.log t) * (Real.log t - 1) + 1) / (Real.log t) ^ 2
  rw [deriv_div (by fun_prop) (by fun_prop) hlog, hnum, Real.deriv_log]
  field_simp [ht0, hlog]
  ring

/-- `g(t) = t · log log t / log t` is strictly increasing on `(1, ∞)`. -/
public lemma strictMonoOn_g :
    StrictMonoOn (fun t : ℝ => t * Real.log (Real.log t) / Real.log t)
      (Set.Ioi 1) := by
  have hcont : ContinuousOn
      (fun t : ℝ => t * Real.log (Real.log t) / Real.log t) (Set.Ioi 1) := by
    have hlog1 : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ioi 1) :=
      continuousOn_id.log (fun x hx => ne_of_gt (lt_trans zero_lt_one hx))
    have hlog2 : ContinuousOn (fun t : ℝ => Real.log (Real.log t)) (Set.Ioi 1) :=
      hlog1.log (fun x hx => ne_of_gt (Real.log_pos hx))
    have hnum : ContinuousOn (fun t : ℝ => t * Real.log (Real.log t))
        (Set.Ioi 1) := by
      change ContinuousOn
        ((id : ℝ → ℝ) * fun t : ℝ => Real.log (Real.log t)) (Set.Ioi 1)
      exact continuousOn_id.mul hlog2
    have hquot := hnum.div hlog1 (fun x hx => ne_of_gt (Real.log_pos hx))
    change ContinuousOn
      (((fun t : ℝ => t * Real.log (Real.log t)) /
        (fun t : ℝ => Real.log t))) (Set.Ioi 1)
    exact hquot
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) hcont ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [deriv_g x hx]
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hnum : 0 < Real.log (Real.log x) * (Real.log x - 1) + 1 := by
    rcases lt_trichotomy (Real.log x) 1 with hlt | heq | hgt
    · have hll : Real.log (Real.log x) < 0 := Real.log_neg hxlog hlt
      have hsub : Real.log x - 1 < 0 := by linarith
      have hprod : 0 < Real.log (Real.log x) * (Real.log x - 1) :=
        mul_pos_of_neg_of_neg hll hsub
      linarith
    · rw [heq, Real.log_one]
      norm_num
    · have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (le_of_lt hgt)
      have hsub : 0 ≤ Real.log x - 1 := by linarith
      have hprod : 0 ≤ Real.log (Real.log x) * (Real.log x - 1) :=
        mul_nonneg hll hsub
      linarith
  exact div_pos hnum (pow_pos hxlog 2)

/-- The absolute threshold from note 04, Step 4. -/
@[expose] public noncomputable def C0 : ℝ := Real.exp (Real.exp (Real.exp 1))

@[simp] public lemma C0_def : C0 = Real.exp (Real.exp (Real.exp 1)) := rfl

public lemma one_lt_C0 : 1 < C0 := by
  unfold C0
  rw [Real.one_lt_exp_iff]
  exact Real.exp_pos (Real.exp 1)

public lemma one_lt_log_of_C0_le {u : ℝ} (hu : C0 ≤ u) : 1 < Real.log u := by
  have hlogu_ge : Real.exp (Real.exp 1) ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (Real.exp 1))) hu
    simpa [C0] using h
  have h1 : 1 < Real.exp (Real.exp 1) := by
    rw [Real.one_lt_exp_iff]
    exact Real.exp_pos 1
  exact lt_of_lt_of_le h1 hlogu_ge

/-- `F(u) = (log_3^* u / log_2^* u) · log u`. -/
@[expose] public noncomputable def F (u : ℝ) : ℝ :=
  (logStar 3 u / logStar 2 u) * Real.log u

@[simp] public lemma F_def (u : ℝ) :
    F u = (logStar 3 u / logStar 2 u) * Real.log u := rfl

/-- On `u ≥ C0`, all truncations are inactive and `F(u) = g(log u)`. -/
public lemma F_eq_g {u : ℝ} (hu : C0 ≤ u) :
    F u = Real.log u * Real.log (Real.log (Real.log u)) /
      Real.log (Real.log u) := by
  have hlogu_ge : Real.exp (Real.exp 1) ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (Real.exp 1))) hu
    simpa [C0] using h
  have hloglog_ge : Real.exp 1 ≤ Real.log (Real.log u) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlogu_ge
    simpa using h
  have h2 : 1 ≤ Real.log (Real.log u) := by
    have h1 : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
    exact le_trans h1 hloglog_ge
  have hlogloglog_ge : 1 ≤ Real.log (Real.log (Real.log u)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hloglog_ge
    simpa using h
  have h2' : 1 ≤ Nat.iterate Real.log 2 u := by simpa using h2
  have h3' : 1 ≤ Nat.iterate Real.log 3 u := by simpa using hlogloglog_ge
  unfold F
  rw [logStar_eq_of_one_le (k := 2) (t := u) h2',
      logStar_eq_of_one_le (k := 3) (t := u) h3']
  simp [Function.iterate_succ_apply']
  ring

/-- `F` is strictly increasing on `[C0, ∞)`. -/
public lemma strictMonoOn_F : StrictMonoOn F (Set.Ici C0) := by
  intro u hu v hv huv
  rw [F_eq_g hu, F_eq_g hv]
  have hlogu : 1 < Real.log u := one_lt_log_of_C0_le hu
  have hlogv : 1 < Real.log v := one_lt_log_of_C0_le hv
  have hloglt : Real.log u < Real.log v :=
    Real.log_lt_log (lt_trans zero_lt_one (lt_of_lt_of_le one_lt_C0 hu)) huv
  exact strictMonoOn_g hlogu hlogv hloglt

end FourTermABC
