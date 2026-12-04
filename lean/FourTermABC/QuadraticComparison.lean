module

public import FourTermABC.Step5
public import FourTermABC.Comparison
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
  QuadraticComparison.lean

  Toward the paper comparison `F(C R²) ≤ C₂(C) F(R)` of
  `notes/39_F_quadratic_comparison.md`.  This file starts with the
  elementary bound `F u ≤ log u` for `u ≥ 2`, which handles the
  compact range.
-/

namespace FourTermABC

/-- For `u ≥ 2`, `log_3^* u ≤ log_2^* u`. -/
public lemma logStar_three_le_logStar_two {u : ℝ} (hu : 2 ≤ u) :
    logStar 3 u ≤ logStar 2 u := by
  rw [logStar_three, logStar_two]
  apply max_le
  · by_cases h : Real.log (Real.log u) ≤ 1
    · -- then logStar 2 u = 1, and the triple log is ≤ 1
      rw [max_eq_right h]
      have hu1 : 0 < Real.log u := Real.log_pos (lt_of_lt_of_le one_lt_two hu)
      have hlog2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
      have hloglog_lower : -1 ≤ Real.log (Real.log u) := by
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
          have h := Real.log_two_gt_d9
          linarith
        have hlog2_lt_one : Real.log 2 < 1 := by
          have h := Real.log_two_lt_d9
          linarith
        have hpos : 0 < Real.log u := hu1
        have hge : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log u) := by
          apply Real.log_le_log (by norm_num)
          linarith
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
          ring
        linarith
      have h_abs : |Real.log (Real.log u)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hlog_le_abs : Real.log (Real.log (Real.log u)) ≤
          |Real.log (Real.log u)| := by
        by_cases hx : Real.log (Real.log u) = 0
        · rw [hx, Real.log_zero]
          positivity
        · rcases lt_or_gt_of_ne hx with hneg | hpos
          · rw [← Real.log_neg_eq_log, abs_of_neg hneg]
            exact Real.log_le_self (le_of_lt (neg_pos.mpr hneg))
          · rw [abs_of_pos hpos]
            exact Real.log_le_self (le_of_lt hpos)
      linarith
    · -- now 1 ≤ log log u, so logStar 2 u = log log u
      rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
      have hpos : 0 < Real.log (Real.log u) :=
        lt_trans one_pos (lt_of_not_ge h)
      exact Real.log_le_self (le_of_lt hpos)
  · exact le_max_right _ _

/-- For `u ≥ 2`, `F u ≤ log u`. -/
public lemma F_le_log {u : ℝ} (hu : 2 ≤ u) : F u ≤ Real.log u := by
  have hlog_nonneg : 0 ≤ Real.log u :=
    le_of_lt (Real.log_pos (lt_of_lt_of_le one_lt_two hu))
  have hratio : logStar 3 u / logStar 2 u ≤ 1 := by
    rw [div_le_one (logStar_pos 2 u)]
    exact logStar_three_le_logStar_two hu
  calc
    F u = (logStar 3 u / logStar 2 u) * Real.log u := rfl
    _ ≤ 1 * Real.log u := mul_le_mul_of_nonneg_right hratio hlog_nonneg
    _ = Real.log u := one_mul _

/-- `g(t) = t · log log t / log t`. -/
@[expose] public noncomputable def g (t : ℝ) : ℝ :=
  t * Real.log (Real.log t) / Real.log t

/-- `g(3t) ≤ 6 g(t)` for `t ≥ e^e`. -/
public lemma g_three_mul_le_hundred {t : ℝ}
    (ht : Real.exp (Real.exp 1) ≤ t) : g (3 * t) ≤ 100 * g t := by
  have ht1 : 1 < t := by
    have h : 1 < Real.exp (Real.exp 1) := by
      rw [Real.one_lt_exp_iff]
      positivity
    exact lt_of_lt_of_le h ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  have hlogt_ge : Real.exp 1 ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) ht
    simpa using h
  have hlogt_ge_one : 1 ≤ Real.log t := le_trans (le_of_lt (by norm_num : (1:ℝ) < Real.exp 1)) hlogt_ge
  have hloglog_ge : 1 ≤ Real.log (Real.log t) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlogt_ge
    simpa using h
  have hloglog_pos : 0 < Real.log (Real.log t) := lt_of_lt_of_le one_pos hloglog_ge
  have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog3_le_three : Real.log 3 ≤ 3 :=
    Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have hA_nonneg : 0 ≤ Real.log (1 + Real.log 3) :=
    Real.log_nonneg (by linarith)
  have hA_le : Real.log (1 + Real.log 3) ≤ 4 := by
    have h := Real.log_le_self (by linarith : (0:ℝ) ≤ 1 + Real.log 3)
    linarith
  have hlog3t_pos : 0 < Real.log (3 * t) := by
    apply Real.log_pos
    nlinarith [ht1]
  have hlog3t_eq : Real.log (3 * t) = Real.log 3 + Real.log t := by
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (ne_of_gt ht0)]
  have hlog3t_ge_logt : Real.log t ≤ Real.log (3 * t) := by
    rw [hlog3t_eq]
    linarith
  have hlog3t_le : Real.log (3 * t) ≤ (1 + Real.log 3) * Real.log t := by
    rw [hlog3t_eq]
    nlinarith [hlogt_ge_one, hlog3_nonneg]
  have hloglog3t_le :
      Real.log (Real.log (3 * t)) ≤ 5 * Real.log (Real.log t) := by
    have hmono : Real.log (Real.log (3 * t)) ≤
        Real.log ((1 + Real.log 3) * Real.log t) :=
      Real.log_le_log hlog3t_pos hlog3t_le
    have hsplit : Real.log ((1 + Real.log 3) * Real.log t) =
        Real.log (1 + Real.log 3) + Real.log (Real.log t) := by
      rw [Real.log_mul (by linarith : (1 + Real.log 3 : ℝ) ≠ 0)
        (ne_of_gt hlogt_pos)]
    rw [hsplit] at hmono
    nlinarith [hA_le, hloglog_ge]
  have hquot :
      Real.log (Real.log (3 * t)) / Real.log (3 * t) ≤
        5 * Real.log (Real.log t) / Real.log t := by
    rw [div_le_div_iff₀ hlog3t_pos hlogt_pos]
    have h1 : Real.log (Real.log (3 * t)) * Real.log t ≤
        (5 * Real.log (Real.log t)) * Real.log t :=
      mul_le_mul_of_nonneg_right hloglog3t_le (le_of_lt hlogt_pos)
    have h2 : (5 * Real.log (Real.log t)) * Real.log t ≤
        (5 * Real.log (Real.log t)) * Real.log (3 * t) :=
      mul_le_mul_of_nonneg_left hlog3t_ge_logt (by positivity)
    linarith
  calc
    g (3 * t) = 3 * t * (Real.log (Real.log (3 * t)) / Real.log (3 * t)) := by
      unfold g
      ring
    _ ≤ 3 * t * (5 * Real.log (Real.log t) / Real.log t) := by
      gcongr
    _ = 15 * g t := by
      unfold g
      ring
    _ ≤ 100 * g t := by
      have hg : 0 ≤ g t := by
        unfold g
        positivity
      nlinarith

/-- Auxiliary scale for the compact range. -/
@[expose] public noncomputable def M (C : ℝ) : ℝ :=
  max (C ^ 3) (C * C0 ^ 2)

/-- Explicit quadratic comparison constant. -/
@[expose] public noncomputable def C2 (C : ℝ) : ℝ :=
  100 + Real.log (M C) / Real.log 2

public lemma one_le_M {C : ℝ} (hC : 1 ≤ C) : 1 ≤ M C := by
  unfold M
  have hC0 : 1 ≤ C0 := le_of_lt one_lt_C0
  have h : 1 ≤ C ^ 3 := by
    nlinarith [hC, sq_nonneg C]
  exact le_trans h (le_max_left _ _)

public lemma log_M_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ Real.log (M C) :=
  Real.log_nonneg (one_le_M hC)

public lemma C2_pos {C : ℝ} (hC : 1 ≤ C) : 0 < C2 C := by
  unfold C2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 0 ≤ Real.log (M C) / Real.log 2 :=
    div_nonneg (log_M_nonneg hC) (le_of_lt hlog2)
  linarith

public lemma one_le_C2 {C : ℝ} (hC : 1 ≤ C) : 1 ≤ C2 C := by
  unfold C2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 0 ≤ Real.log (M C) / Real.log 2 :=
    div_nonneg (log_M_nonneg hC) (le_of_lt hlog2)
  linarith

/-- The quadratic comparison `F(C R²) ≤ C₂(C) F(R)` for `C ≥ 1`,
`R ≥ 2`.  This is a crude explicit version of the paper comparison
(note 39). -/
public theorem F_quadratic_comparison {C R : ℝ} (hC : 1 ≤ C) (hR : 2 ≤ R) :
    F (C * R ^ 2) ≤ C2 C * F R := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_two hR
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hF_lower : Real.log 2 ≤ F R := F_lower hR
  have hF_pos : 0 < F R := lt_of_lt_of_le (Real.log_pos (by norm_num)) hF_lower
  by_cases hbig : C0 ≤ R ∧ C ≤ R
  · -- large R: use g and g(3t) ≤ 100 g(t)
    obtain ⟨hR_C0, hRC⟩ := hbig
    have hlogR_ge : Real.exp (Real.exp 1) ≤ Real.log R := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp (Real.exp 1))) hR_C0
      simpa [C0, Real.log_exp] using h
    have hlogR_gt1 : 1 < Real.log R := by
      have h : 1 < Real.exp (Real.exp 1) := by
        rw [Real.one_lt_exp_iff]
        positivity
      exact lt_of_lt_of_le h hlogR_ge
    have hlogC_le : Real.log C ≤ Real.log R :=
      Real.log_le_log hC0 hRC
    have hlogR_pos : 0 < Real.log R := Real.log_pos (lt_of_lt_of_le one_lt_two hR)
    have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC
    have hargA : (Real.log C + 2 * Real.log R) ∈ Set.Ioi (1 : ℝ) := by
      show 1 < Real.log C + 2 * Real.log R
      nlinarith [hlogR_gt1, hlogC_nonneg]
    have harg2 : (3 * Real.log R) ∈ Set.Ioi (1 : ℝ) := by
      show 1 < 3 * Real.log R
      nlinarith [hlogR_gt1]
    have hle_arg : Real.log C + 2 * Real.log R ≤ 3 * Real.log R := by
      linarith
    have hmono : MonotoneOn (fun t : ℝ => t * Real.log (Real.log t) / Real.log t)
        (Set.Ioi (1 : ℝ)) := strictMonoOn_g.monotoneOn
    have hg_le : g (Real.log C + 2 * Real.log R) ≤ g (3 * Real.log R) := by
      unfold g
      exact hmono hargA harg2 hle_arg
    have hC0_CR2 : C0 ≤ C * R ^ 2 := by
      have hR2 : C0 ≤ R ^ 2 := by
        nlinarith [le_of_lt one_lt_C0, hR_C0, sq_nonneg (R - 1)]
      nlinarith [hC, hR2, hC0, le_of_lt one_lt_C0]
    have hlogCR2 : Real.log (C * R ^ 2) = Real.log C + 2 * Real.log R := by
      rw [Real.log_mul (ne_of_gt hC0) (ne_of_gt (pow_pos hR0 2))]
      rw [Real.log_pow]
      ring
    have hFCR2 : F (C * R ^ 2) = g (Real.log C + 2 * Real.log R) := by
      rw [F_eq_g hC0_CR2, hlogCR2]
      rfl
    have hFR : F R = g (Real.log R) := F_eq_g hR_C0
    have hg100 := g_three_mul_le_hundred hlogR_ge
    have hbound : F (C * R ^ 2) ≤ 100 * F R := by
      rw [hFCR2, hFR]
      exact le_trans hg_le hg100
    have hC2_ge : 100 ≤ C2 C := by
      unfold C2
      have h : 0 ≤ Real.log (M C) / Real.log 2 :=
        div_nonneg (log_M_nonneg hC) (le_of_lt (Real.log_pos (by norm_num)))
      linarith
    calc
      F (C * R ^ 2) ≤ 100 * F R := hbound
      _ ≤ C2 C * F R := mul_le_mul_of_nonneg_right hC2_ge (le_of_lt hF_pos)
  · -- compact range: F ≤ log and F(R) ≥ log 2
    have hsmall : R < C ∨ R < C0 := by
      by_contra h
      push Not at h
      exact hbig ⟨h.2, h.1⟩
    have hCR2_pos : 0 < C * R ^ 2 := mul_pos hC0 (pow_pos hR0 2)
    have hCR2_ge2 : 2 ≤ C * R ^ 2 := by
      have hR2 : 4 ≤ R ^ 2 := by nlinarith
      nlinarith [hC, hR2]
    have hCR2_le_M : C * R ^ 2 ≤ M C := by
      unfold M
      rcases hsmall with hRC | hR_C0
      · have hR2_le : R ^ 2 ≤ C ^ 2 := by nlinarith [hRC, hC0]
        calc
          C * R ^ 2 ≤ C * C ^ 2 := by gcongr
          _ = C ^ 3 := by ring
          _ ≤ max (C ^ 3) (C * C0 ^ 2) := le_max_left _ _
      · have hR2_le : R ^ 2 ≤ C0 ^ 2 := by nlinarith [hR_C0, hR0]
        calc
          C * R ^ 2 ≤ C * C0 ^ 2 := by gcongr
          _ ≤ max (C ^ 3) (C * C0 ^ 2) := le_max_right _ _
    have hlogCR2_le : Real.log (C * R ^ 2) ≤ Real.log (M C) :=
      Real.log_le_log hCR2_pos hCR2_le_M
    have hF_le : F (C * R ^ 2) ≤ Real.log (M C) :=
      le_trans (F_le_log hCR2_ge2) hlogCR2_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM_nonneg : 0 ≤ Real.log (M C) := log_M_nonneg hC
    have hratio : Real.log (M C) ≤
        (Real.log (M C) / Real.log 2) * F R := by
      calc
        Real.log (M C) = (Real.log (M C) / Real.log 2) * Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        _ ≤ (Real.log (M C) / Real.log 2) * F R :=
          mul_le_mul_of_nonneg_left hF_lower
            (div_nonneg hlogM_nonneg (le_of_lt hlog2_pos))
    have hC2_ge : Real.log (M C) / Real.log 2 ≤ C2 C := by
      unfold C2
      linarith
    calc
      F (C * R ^ 2) ≤ Real.log (M C) := hF_le
      _ ≤ (Real.log (M C) / Real.log 2) * F R := hratio
      _ ≤ C2 C * F R := mul_le_mul_of_nonneg_right hC2_ge (le_of_lt hF_pos)

end FourTermABC
