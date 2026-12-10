module

public import FourTermABC.N5TupleAlphaD
public import FourTermABC.QuadraticComparison
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
  N5HOff.lean

  Combinatorial core of the paper's H-off reduction: from a five-term
  tuple with `H` off the small pair, form `a+b+s=0`, divide by
  `d=gcd(a,s)`, and obtain the pairwise coprime triple `aq,bq,sq`.
-/

namespace FourTermABC

/-- Data for the divided triple in the H-off reduction. -/
public structure HOffData where
  a : ℤ
  b : ℤ
  s : ℤ
  d : ℕ
  aq : ℤ
  bq : ℤ
  sq : ℤ
  hd : 0 < d
  ha : a = aq * (d : ℤ)
  hb : b = bq * (d : ℤ)
  hs : s = sq * (d : ℤ)
  hsum : a + b + s = 0
  hgcd : d = Int.gcd a s
  H : ℕ
  hHpos : 0 < H
  haH : a.natAbs = H
  hs_lt_a : s.natAbs < a.natAbs
  hs_le_b : s.natAbs ≤ b.natAbs
  hb_le : b.natAbs ≤ 2 * H
  hs_ne : s ≠ 0
  ha_pos : 0 < a
  hb_neg : b < 0
  R : ℕ

namespace HOffData

/-- Package a concrete divided triple.  The gcd and the three divisions
are constructed; only the sign/size facts remain as hypotheses. -/
public def ofTerms (a b s : ℤ) (H R : ℕ)
    (ha_pos : 0 < a) (hb_neg : b < 0)
    (hH : a.natAbs = H) (hHpos : 0 < H)
    (hs_lt : s.natAbs < a.natAbs) (hs_le_b : s.natAbs ≤ b.natAbs)
    (hb_le : b.natAbs ≤ 2 * H) (hs_ne : s ≠ 0)
    (hsum : a + b + s = 0) : HOffData :=
  let d : ℕ := Int.gcd a s
  have hb_eq : b = -(a + s) := by linarith
  have hdvd_b : (d : ℤ) ∣ b := by
    have ha' : (d : ℤ) ∣ a := Int.gcd_dvd_left a s
    have hs' : (d : ℤ) ∣ s := Int.gcd_dvd_right a s
    have h : (d : ℤ) ∣ -(a + s) := dvd_neg.mpr (dvd_add ha' hs')
    rwa [hb_eq]
  { a := a
    b := b
    s := s
    d := d
    aq := a / (d : ℤ)
    bq := b / (d : ℤ)
    sq := s / (d : ℤ)
    hd := Int.gcd_pos_of_ne_zero_left s (ne_of_gt ha_pos)
    ha := (Int.ediv_mul_cancel (Int.gcd_dvd_left a s)).symm
    hb := (Int.ediv_mul_cancel hdvd_b).symm
    hs := (Int.ediv_mul_cancel (Int.gcd_dvd_right a s)).symm
    hsum := hsum
    hgcd := rfl
    H := H
    hHpos := hHpos
    haH := hH
    hs_lt_a := hs_lt
    hs_le_b := hs_le_b
    hb_le := hb_le
    hs_ne := hs_ne
    ha_pos := ha_pos
    hb_neg := hb_neg
    R := R }

/-- Label a five-term tuple as `a=x₀`, `b=x₁+x₂`, `s=x₃+x₄`. -/
public def ofTuple (x₀ x₁ x₂ x₃ x₄ : ℤ) (H R : ℕ)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 0)
    (hx₀pos : 0 < x₀) (hx₀H : x₀.natAbs = H) (hHpos : 0 < H)
    (hs_ne : x₃ + x₄ ≠ 0)
    (hs_lt : (x₃ + x₄).natAbs < H)
    (h2s : 2 * (x₃ + x₄).natAbs ≤ H) : HOffData :=
  have hb_neg : x₁ + x₂ < 0 := by
    have hlt : (x₃ + x₄).natAbs < x₀.natAbs := by
      rw [hx₀H]
      exact hs_lt
    have hs_abs : |x₃ + x₄| < x₀ := by
      have h2 : ((x₃ + x₄).natAbs : ℤ) < (x₀.natAbs : ℤ) := by
        exact_mod_cast hlt
      rwa [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hx₀pos] at h2
    have hs_gt : -x₀ < x₃ + x₄ := (abs_lt.mp hs_abs).1
    linarith
  have hs_le_b : (x₃ + x₄).natAbs ≤ (x₁ + x₂).natAbs := by
    let s : ℤ := x₃ + x₄
    have ha_abs : (x₀.natAbs : ℤ) = x₀ := by
      rw [Int.natCast_natAbs, abs_of_pos hx₀pos]
    have h2Z : 2 * (s.natAbs : ℤ) ≤ x₀ := by
      have h : 2 * (s.natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast h2s
      rwa [← hx₀H, ha_abs] at h
    have h2abs : 2 * |s| ≤ x₀ := by
      rwa [Int.natCast_natAbs] at h2Z
    have hs_abs_lt : |s| < x₀ := by
      nlinarith [h2abs, abs_nonneg s, hx₀pos]
    have hsum_pos : 0 < x₀ + s := by
      have h := (abs_lt.mp hs_abs_lt).1
      linarith
    have hmain : |s| ≤ x₀ + s := by
      nlinarith [h2abs, neg_abs_le s]
    have hb_eq : x₁ + x₂ = -(x₀ + s) := by
      dsimp [s]
      linarith
    have hInt : (s.natAbs : ℤ) ≤ ((x₁ + x₂).natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, hb_eq, abs_neg,
        abs_of_pos hsum_pos]
      exact hmain
    exact_mod_cast hInt
  have hb_le : (x₁ + x₂).natAbs ≤ 2 * H := by
    have hb_eq : x₁ + x₂ = -(x₀ + (x₃ + x₄)) := by linarith
    calc
      (x₁ + x₂).natAbs = (x₀ + (x₃ + x₄)).natAbs := by
        rw [hb_eq, Int.natAbs_neg]
      _ ≤ x₀.natAbs + (x₃ + x₄).natAbs := Int.natAbs_add_le _ _
      _ ≤ H + H := by
        rw [hx₀H]
        exact Nat.add_le_add_left (le_of_lt hs_lt) H
      _ = 2 * H := by ring
  ofTerms x₀ (x₁ + x₂) (x₃ + x₄) H R hx₀pos hb_neg hx₀H hHpos
    (by rw [hx₀H]; exact hs_lt) hs_le_b hb_le hs_ne (by linarith)

public lemma divided_sum (D : HOffData) : D.aq + D.bq + D.sq = 0 := by
  have h1 : D.a = D.aq * (D.d : ℤ) := D.ha
  have h2 : D.b = D.bq * (D.d : ℤ) := D.hb
  have h3 : D.s = D.sq * (D.d : ℤ) := D.hs
  have h : (D.aq + D.bq + D.sq) * (D.d : ℤ) = 0 := by
    calc
      (D.aq + D.bq + D.sq) * (D.d : ℤ) = D.a + D.b + D.s := by
        rw [h1, h2, h3]
        ring
      _ = 0 := D.hsum
  have hd0 : (D.d : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt D.hd
  exact (mul_eq_zero.mp h).resolve_right hd0

public lemma aq_pos (D : HOffData) : 0 < D.aq := by
  have hdpos : (0 : ℤ) < (D.d : ℤ) := by exact_mod_cast D.hd
  have h : 0 < D.aq * (D.d : ℤ) := by
    rw [← D.ha]
    exact D.ha_pos
  exact (mul_pos_iff_of_pos_right hdpos).mp h

public lemma bq_neg (D : HOffData) : D.bq < 0 := by
  have hdpos : (0 : ℤ) < (D.d : ℤ) := by exact_mod_cast D.hd
  have h : D.bq * (D.d : ℤ) < 0 := by
    rw [← D.hb]
    exact D.hb_neg
  by_contra hbq
  have hnonneg : 0 ≤ D.bq := le_of_not_gt hbq
  have : 0 ≤ D.bq * (D.d : ℤ) := mul_nonneg hnonneg hdpos.le
  linarith

public lemma dvd_a (D : HOffData) : (D.d : ℤ) ∣ D.a :=
  ⟨D.aq, by rw [D.ha]; ring⟩

public lemma dvd_b (D : HOffData) : (D.d : ℤ) ∣ D.b :=
  ⟨D.bq, by rw [D.hb]; ring⟩

public lemma dvd_s (D : HOffData) : (D.d : ℤ) ∣ D.s :=
  ⟨D.sq, by rw [D.hs]; ring⟩

public lemma gcd_eq (D : HOffData) :
    GCDMonoid.gcd D.a D.s = (D.d : ℤ) := by
  rw [← Int.coe_gcd, ← D.hgcd]

public lemma isCoprime_aq_sq (D : HOffData) : IsCoprime D.aq D.sq := by
  have hd0 : (D.d : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt D.hd
  have hcop := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero
    (p := D.a) (q := D.s) (by rw [D.gcd_eq]; exact hd0)
  have ha_div : D.a / GCDMonoid.gcd D.a D.s = D.aq := by
    rw [D.gcd_eq, D.ha]
    simpa [mul_comm] using Int.mul_ediv_cancel_left D.aq hd0
  have hs_div : D.s / GCDMonoid.gcd D.a D.s = D.sq := by
    rw [D.gcd_eq, D.hs]
    simpa [mul_comm] using Int.mul_ediv_cancel_left D.sq hd0
  simpa [ha_div, hs_div] using hcop

public lemma bq_eq_neg (D : HOffData) : D.bq = -(D.aq + D.sq) := by
  linarith [D.divided_sum]

public lemma isCoprime_aq_bq (D : HOffData) : IsCoprime D.aq D.bq := by
  have h := D.isCoprime_aq_sq.symm.add_mul_left_left (1 : ℤ)
  have h' : IsCoprime D.aq (D.aq + D.sq) := by
    simpa [add_comm] using h.symm
  rw [D.bq_eq_neg]
  exact h'.neg_right

public lemma isCoprime_bq_sq (D : HOffData) : IsCoprime D.bq D.sq := by
  have h := D.isCoprime_aq_sq.add_mul_left_left (1 : ℤ)
  rw [D.bq_eq_neg]
  simpa using h.neg_left

/-- The largest divided term. -/
public def c' (D : HOffData) : ℕ :=
  max (max D.aq.natAbs D.bq.natAbs) D.sq.natAbs

/-- The smallest divided term. -/
public def z' (D : HOffData) : ℕ :=
  min (min D.aq.natAbs D.bq.natAbs) D.sq.natAbs

public lemma aq_mul_d (D : HOffData) : D.aq.natAbs * D.d = D.H := by
  have h : D.a.natAbs = D.aq.natAbs * D.d := by
    rw [D.ha, Int.natAbs_mul, Int.natAbs_natCast]
  exact h.symm.trans D.haH

public lemma c'_ge (D : HOffData) : D.H / D.d ≤ D.c' := by
  have hdiv : D.H / D.d = D.aq.natAbs := by
    rw [← D.aq_mul_d]
    exact Nat.mul_div_left _ D.hd
  rw [hdiv]
  unfold c'
  exact le_trans (le_max_left _ _) (le_max_left _ _)

public lemma sq_mul_d (D : HOffData) : D.sq.natAbs * D.d = D.s.natAbs := by
  have h : D.s.natAbs = D.sq.natAbs * D.d := by
    rw [D.hs, Int.natAbs_mul, Int.natAbs_natCast]
  exact h.symm

public lemma sq_lt_aq (D : HOffData) : D.sq.natAbs < D.aq.natAbs := by
  have ha : D.a.natAbs = D.aq.natAbs * D.d := by
    rw [D.ha, Int.natAbs_mul, Int.natAbs_natCast]
  have h := D.hs_lt_a
  rw [← D.sq_mul_d, ha] at h
  exact Nat.lt_of_mul_lt_mul_right h

public lemma sq_le_bq (D : HOffData) : D.sq.natAbs ≤ D.bq.natAbs := by
  have hb : D.b.natAbs = D.bq.natAbs * D.d := by
    rw [D.hb, Int.natAbs_mul, Int.natAbs_natCast]
  have h := D.hs_le_b
  rw [← D.sq_mul_d, hb] at h
  exact Nat.le_of_mul_le_mul_right h D.hd

public lemma z'_eq (D : HOffData) : D.z' = D.sq.natAbs := by
  have hle : D.sq.natAbs ≤ min D.aq.natAbs D.bq.natAbs :=
    Nat.le_min.mpr ⟨le_of_lt D.sq_lt_aq, D.sq_le_bq⟩
  unfold z'
  exact Nat.min_eq_right hle

public lemma aq_eq (D : HOffData) : D.aq.natAbs = D.H / D.d := by
  symm
  rw [← D.aq_mul_d]
  exact Nat.mul_div_left _ D.hd

public lemma bq_mul_d (D : HOffData) : D.bq.natAbs * D.d = D.b.natAbs := by
  have h : D.b.natAbs = D.bq.natAbs * D.d := by
    rw [D.hb, Int.natAbs_mul, Int.natAbs_natCast]
  exact h.symm

public lemma bq_le_two_Hd (D : HOffData) : D.bq.natAbs ≤ 2 * D.H / D.d := by
  have h : D.bq.natAbs * D.d ≤ 2 * D.H := by
    rw [D.bq_mul_d]
    exact D.hb_le
  exact (Nat.le_div_iff_mul_le D.hd).mpr h

public lemma sq_le_Hd (D : HOffData) : D.sq.natAbs ≤ D.H / D.d := by
  have h : D.sq.natAbs < D.H / D.d := by
    rw [← D.aq_eq]
    exact D.sq_lt_aq
  exact le_of_lt h

public lemma c'_le (D : HOffData) : D.c' ≤ 2 * D.H / D.d := by
  have hHle : D.H / D.d ≤ 2 * D.H / D.d :=
    Nat.div_le_div_right (by omega)
  have haq : D.aq.natAbs ≤ 2 * D.H / D.d := by
    rw [D.aq_eq]
    exact hHle
  have hsq : D.sq.natAbs ≤ 2 * D.H / D.d :=
    le_trans D.sq_le_Hd hHle
  unfold c'
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haq, D.bq_le_two_Hd⟩, hsq⟩

public lemma c'_le_twoH (D : HOffData) : D.c' ≤ 2 * D.H :=
  le_trans D.c'_le (Nat.div_le_self _ _)

public lemma sq_ne_zero (D : HOffData) : D.sq.natAbs ≠ 0 := by
  intro h
  have hz : D.sq = 0 := Int.natAbs_eq_zero.mp h
  apply D.hs_ne
  rw [D.hs, hz]
  simp

public lemma z'_pos (D : HOffData) : 0 < D.z' := by
  rw [D.z'_eq]
  exact Nat.pos_of_ne_zero D.sq_ne_zero

public lemma z'_le_c' (D : HOffData) : D.z' ≤ D.c' := by
  unfold z' c'
  exact le_trans (Nat.min_le_right _ _) (le_max_right _ _)

public lemma c'_pos (D : HOffData) : 0 < D.c' :=
  lt_of_lt_of_le D.z'_pos D.z'_le_c'

public lemma logStar_two_c'_le (D : HOffData) :
    logStar 2 (D.c' : ℝ) ≤ logStar 2 ((2 * D.H : ℕ) : ℝ) := by
  let C : ℝ := (D.c' : ℝ)
  let T : ℝ := ((2 * D.H : ℕ) : ℝ)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact_mod_cast Nat.succ_le_of_lt D.c'_pos
  have hT2 : 2 ≤ T := by
    dsimp [T]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt D.hHpos)
  have hCT : C ≤ T := by
    dsimp [C, T]
    exact_mod_cast D.c'_le_twoH
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hT2
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC1
  rcases lt_or_eq_of_le hlogC_nonneg with hlogCpos | hlogCzero
  · have hlog_le : Real.log C ≤ Real.log T := Real.log_le_log hCpos hCT
    have hloglog_le : Real.log (Real.log C) ≤ Real.log (Real.log T) :=
      Real.log_le_log hlogCpos hlog_le
    rw [logStar_two, logStar_two]
    exact max_le_max hloglog_le (le_refl 1)
  · have hstarC : logStar 2 C = 1 := by
      rw [logStar_two, ← hlogCzero]
      norm_num
    rw [hstarC]
    exact one_le_logStar 2 T

public lemma logStar_two_twoH_le
    (D : HOffData) (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ)) :
    logStar 2 ((2 * D.H : ℕ) : ℝ) ≤ logStar 2 (D.H : ℝ) + 1 := by
  let L : ℝ := Real.log (D.H : ℝ)
  have hHpos : (0 : ℝ) < (D.H : ℝ) := by exact_mod_cast D.hHpos
  have hL_ge : Real.exp 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) heH
    simpa [L, Real.log_exp] using h
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num : (1 : ℝ) < Real.exp 1) hL_ge
  have hlog2H_eq : Real.log (2 * (D.H : ℝ)) = Real.log 2 + L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hHpos)]
  have hlog2H_ge1 : 1 ≤ Real.log (2 * (D.H : ℝ)) := by
    rw [hlog2H_eq]
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hloglogH : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) hL_ge
    simpa using h
  have hlog2H_ge_e : Real.exp 1 ≤ Real.log (2 * (D.H : ℝ)) := by
    rw [hlog2H_eq]
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hloglog2H : 1 ≤ Real.log (Real.log (2 * (D.H : ℝ))) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlog2H_ge_e
    simpa using h
  have hcast : ((2 * D.H : ℕ) : ℝ) = 2 * (D.H : ℝ) := by
    push_cast
    ring
  have hstar2H : logStar 2 ((2 * D.H : ℕ) : ℝ) =
      Real.log (Real.log (2 * (D.H : ℝ))) := by
    rw [hcast, logStar_eq_of_one_le (k := 2) hloglog2H]
    norm_num [Function.iterate_succ, Function.comp_def]
  have hstarH : logStar 2 (D.H : ℝ) = Real.log L := by
    rw [logStar_eq_of_one_le (k := 2) hloglogH]
    norm_num [L, Function.iterate_succ, Function.comp_def]
  rw [hstar2H, hstarH]
  have hTpos : 0 < Real.log (2 * (D.H : ℝ)) := lt_of_lt_of_le zero_lt_one hlog2H_ge1
  have hTle : Real.log (2 * (D.H : ℝ)) ≤ L + 1 := by
    rw [hlog2H_eq]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlog_le : Real.log (Real.log (2 * (D.H : ℝ))) ≤ Real.log (L + 1) :=
    Real.log_le_log hTpos hTle
  have hlogL1 : Real.log (L + 1) ≤ Real.log L + 1 := by
    have hxpos : 0 < (L + 1) / L := div_pos (by linarith) hLpos
    have h := Real.log_le_sub_one_of_pos hxpos
    have hlogdiv : Real.log ((L + 1) / L) = Real.log (L + 1) - Real.log L := by
      rw [Real.log_div (by linarith : L + 1 ≠ 0) (ne_of_gt hLpos)]
    have hsub : (L + 1) / L - 1 = 1 / L := by
      field_simp [ne_of_gt hLpos]
      ring
    have hinv : 1 / L ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  linarith

public lemma logStar_two_c'_le_add_one
    (D : HOffData) (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ)) :
    logStar 2 (D.c' : ℝ) ≤ logStar 2 (D.H : ℝ) + 1 :=
  le_trans D.logStar_two_c'_le (D.logStar_two_twoH_le heH)

public lemma max_abs_eq_min_add (D : HOffData) :
    max D.aq.natAbs D.bq.natAbs =
      min D.aq.natAbs D.bq.natAbs + D.sq.natAbs := by
  have hbq_eq : D.bq = -(D.aq + D.sq) := by linarith [D.divided_sum]
  have haq_eq : D.aq = -(D.bq + D.sq) := by linarith [D.divided_sum]
  by_cases hsq : 0 ≤ D.sq
  · have hbq_abs : D.bq.natAbs = D.aq.natAbs + D.sq.natAbs := by
      rw [hbq_eq, Int.natAbs_neg]
      exact Int.natAbs_add_of_nonneg (le_of_lt D.aq_pos) hsq
    omega
  · have hsqneg : D.sq < 0 := lt_of_not_ge hsq
    have haq_abs : D.aq.natAbs = D.bq.natAbs + D.sq.natAbs := by
      rw [haq_eq, Int.natAbs_neg]
      exact Int.natAbs_add_of_nonpos (le_of_lt D.bq_neg) (le_of_lt hsqneg)
    omega

/-- The small PSM term `a=|sq|`. -/
public def psmA (D : HOffData) : ℕ := D.sq.natAbs
/-- The middle PSM term `b=min(|aq|,|bq|)`. -/
public def psmB (D : HOffData) : ℕ := min D.aq.natAbs D.bq.natAbs
/-- The largest PSM term `c=max(|aq|,|bq|)`. -/
public def psmC (D : HOffData) : ℕ := max D.aq.natAbs D.bq.natAbs

public lemma psm_sum (D : HOffData) : D.psmA + D.psmB = D.psmC := by
  unfold psmA psmB psmC
  have h := D.max_abs_eq_min_add
  omega

public lemma psmA_pos (D : HOffData) : 0 < D.psmA := by
  unfold psmA
  exact Nat.pos_of_ne_zero D.sq_ne_zero

public lemma psmB_pos (D : HOffData) : 0 < D.psmB := by
  unfold psmB
  by_cases h : D.aq.natAbs ≤ D.bq.natAbs
  · rw [Nat.min_eq_left h]
    exact Int.natAbs_pos.mpr (ne_of_gt D.aq_pos)
  · have hb : D.bq.natAbs ≤ D.aq.natAbs := le_of_not_ge h
    rw [Nat.min_eq_right hb]
    exact Int.natAbs_pos.mpr (ne_of_lt D.bq_neg)

public lemma psmC_pos (D : HOffData) : 0 < D.psmC := by
  unfold psmC
  exact lt_of_lt_of_le D.psmB_pos (by
    unfold psmB
    exact le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _))

private lemma coprime_min_left {a b c : ℕ}
    (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) :
    Nat.Coprime (min a b) c := by
  by_cases h : a ≤ b
  · simpa [Nat.min_eq_left h] using ha
  · have h' : b ≤ a := le_of_not_ge h
    simpa [Nat.min_eq_right h'] using hb

private lemma coprime_max_left {a b c : ℕ}
    (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) :
    Nat.Coprime (max a b) c := by
  by_cases h : a ≤ b
  · simpa [Nat.max_eq_right h] using hb
  · have h' : b ≤ a := le_of_not_ge h
    simpa [Nat.max_eq_left h'] using ha

private lemma coprime_min_max {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime (min a b) (max a b) := by
  by_cases hab : a ≤ b
  · simpa [Nat.min_eq_left hab, Nat.max_eq_right hab] using h
  · have hba : b ≤ a := le_of_not_ge hab
    simpa [Nat.min_eq_right hba, Nat.max_eq_left hba] using h.symm

public lemma psm_coprime_AB (D : HOffData) :
    Nat.Coprime D.psmA D.psmB := by
  have h1 : Nat.Coprime D.aq.natAbs D.sq.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp D.isCoprime_aq_sq
  have h2 : Nat.Coprime D.bq.natAbs D.sq.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp D.isCoprime_bq_sq
  unfold psmA psmB
  exact (coprime_min_left h1 h2).symm

public lemma psm_coprime_AC (D : HOffData) :
    Nat.Coprime D.psmA D.psmC := by
  have h1 : Nat.Coprime D.aq.natAbs D.sq.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp D.isCoprime_aq_sq
  have h2 : Nat.Coprime D.bq.natAbs D.sq.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp D.isCoprime_bq_sq
  unfold psmA psmC
  exact (coprime_max_left h1 h2).symm

public lemma psm_coprime_BC (D : HOffData) :
    Nat.Coprime D.psmB D.psmC := by
  have h : Nat.Coprime D.aq.natAbs D.bq.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp D.isCoprime_aq_bq
  unfold psmB psmC
  exact coprime_min_max h

public lemma psmB_mul_psmC (D : HOffData) :
    D.psmB * D.psmC = D.aq.natAbs * D.bq.natAbs := by
  unfold psmB psmC
  by_cases h : D.aq.natAbs ≤ D.bq.natAbs
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · have h' : D.bq.natAbs ≤ D.aq.natAbs := le_of_not_ge h
    rw [Nat.min_eq_right h', Nat.max_eq_left h']
    exact Nat.mul_comm _ _

public lemma psmC_eq_c' (D : HOffData) : D.psmC = D.c' := by
  have h : D.sq.natAbs ≤ D.psmC := by
    unfold psmC
    exact le_trans (le_of_lt D.sq_lt_aq) (Nat.le_max_left _ _)
  unfold c' psmC
  exact (Nat.max_eq_left h).symm

public lemma psmA_eq_z' (D : HOffData) : D.psmA = D.z' := by
  rw [D.z'_eq]
  rfl

public lemma psm_bound (D : HOffData) :
    ∃ κ : ℝ, 0 < κ ∧
      Real.log ((D.psmC : ℝ) / (D.psmA : ℝ)) /
          logStar 2 (D.psmC : ℝ) ≤
        Real.exp
          (κ * (logStar 3 ((rad ((D.psmB * D.psmC : ℕ) : ℤ)) : ℝ) /
                logStar 2 ((rad ((D.psmB * D.psmC : ℕ) : ℤ)) : ℝ)) *
           Real.log ((rad ((D.psmB * D.psmC : ℕ) : ℤ)) : ℝ)) := by
  obtain ⟨κ, hκ, h⟩ := theorem_2_2
  exact ⟨κ, hκ, h D.psmA D.psmB D.psmC
    D.psmA_pos D.psmB_pos D.psmC_pos
    D.psm_coprime_AB D.psm_coprime_AC D.psm_coprime_BC
    D.psm_sum⟩

public lemma psm_bound' (D : HOffData) :
    ∃ κ : ℝ, 0 < κ ∧
      Real.log ((D.c' : ℝ) / (D.z' : ℝ)) /
          logStar 2 (D.c' : ℝ) ≤
        Real.exp
          (κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
                logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
           Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) := by
  obtain ⟨κ, hκ, h⟩ := D.psm_bound
  rw [D.psmB_mul_psmC] at h
  exact ⟨κ, hκ, by
    simpa [D.psmC_eq_c', D.psmA_eq_z'] using h⟩

public lemma H_mul_z'_le_c'_mul_s (D : HOffData) :
    D.H * D.z' ≤ D.c' * D.s.natAbs := by
  have haq : D.aq.natAbs ≤ D.c' := by
    rw [D.aq_eq]
    exact D.c'_ge
  have hc : D.H ≤ D.c' * D.d := by
    rw [← D.aq_mul_d]
    exact Nat.mul_le_mul_right D.d haq
  calc
    D.H * D.z' = D.H * D.sq.natAbs := by rw [D.z'_eq]
    _ ≤ (D.c' * D.d) * D.sq.natAbs := Nat.mul_le_mul_right _ hc
    _ = D.c' * (D.sq.natAbs * D.d) := by ring
    _ = D.c' * D.s.natAbs := by rw [D.sq_mul_d]

public lemma exp_le_c'_div_z'
    (D : HOffData) {E : ℝ}
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E) :
    Real.exp E ≤ (D.c' : ℝ) / (D.z' : ℝ) := by
  have hs : (0 : ℝ) < (D.s.natAbs : ℝ) := by
    have hne : D.s.natAbs ≠ 0 := by
      intro h
      exact D.hs_ne (Int.natAbs_eq_zero.mp h)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hz : (0 : ℝ) < (D.z' : ℝ) := by exact_mod_cast D.z'_pos
  have hexp_le : Real.exp E ≤ (D.H : ℝ) / (D.s.natAbs : ℝ) := by
    rw [le_div_iff₀ hs]
    have h := (le_div_iff₀ (Real.exp_pos E)).mp hT
    calc
      Real.exp E * (D.s.natAbs : ℝ) = (D.s.natAbs : ℝ) * Real.exp E := by ring
      _ ≤ (D.H : ℝ) := h
  have hratio : (D.H : ℝ) / (D.s.natAbs : ℝ) ≤
      (D.c' : ℝ) / (D.z' : ℝ) := by
    rw [div_le_div_iff₀ hs hz]
    exact_mod_cast D.H_mul_z'_le_c'_mul_s
  exact le_trans hexp_le hratio


public lemma absorption (D : HOffData) {E : ℝ} (hE : 0 < E)
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧
      E / (logStar 2 (D.H : ℝ) + 1) ≤
        Real.exp
          (κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
                logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
           Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) := by
  obtain ⟨κ, hκ, hpsm⟩ := D.psm_bound'
  have hexp : Real.exp E ≤ (D.c' : ℝ) / (D.z' : ℝ) :=
    exp_le_c'_div_z' D hT
  have hratio_pos : 0 < (D.c' : ℝ) / (D.z' : ℝ) :=
    div_pos (by exact_mod_cast D.c'_pos) (by exact_mod_cast D.z'_pos)
  have hlog_ratio : E ≤ Real.log ((D.c' : ℝ) / (D.z' : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos E) hexp
    simpa using h
  have hc : (0 : ℝ) < (D.c' : ℝ) := by exact_mod_cast D.c'_pos
  have hcStar : (0 : ℝ) < logStar 2 (D.c' : ℝ) := logStar_pos 2 _
  have hH1 : (0 : ℝ) < logStar 2 (D.H : ℝ) + 1 := by
    have := logStar_pos 2 (D.H : ℝ)
    linarith
  have hlogStar : logStar 2 (D.c' : ℝ) ≤ logStar 2 (D.H : ℝ) + 1 :=
    D.logStar_two_c'_le_add_one heH
  have hstep1 : E / (logStar 2 (D.H : ℝ) + 1) ≤
      E / logStar 2 (D.c' : ℝ) := by
    rw [div_le_div_iff₀ hH1 hcStar]
    exact mul_le_mul_of_nonneg_left hlogStar hE.le
  have hstep2 : E / logStar 2 (D.c' : ℝ) ≤
      Real.log ((D.c' : ℝ) / (D.z' : ℝ)) / logStar 2 (D.c' : ℝ) :=
    div_le_div_of_nonneg_right hlog_ratio (le_of_lt hcStar)
  exact ⟨κ, hκ, le_trans hstep1 (le_trans hstep2 hpsm)⟩

public lemma H_div_s_le_c'_div_z' (D : HOffData) :
    D.H / D.s.natAbs ≤ D.c' / D.z' := by
  have hratio : D.H / D.s.natAbs =
      D.aq.natAbs / D.sq.natAbs := by
    rw [← D.aq_mul_d, ← D.sq_mul_d]
    simpa [mul_comm] using Nat.mul_div_mul_left D.aq.natAbs D.sq.natAbs D.hd
  have haq : D.aq.natAbs ≤ D.c' := by
    rw [D.aq_eq]
    exact D.c'_ge
  have h1 : D.aq.natAbs / D.sq.natAbs ≤ D.c' / D.sq.natAbs :=
    Nat.div_le_div_right haq
  calc
    D.H / D.s.natAbs = D.aq.natAbs / D.sq.natAbs := hratio
    _ ≤ D.c' / D.sq.natAbs := h1
    _ = D.c' / D.z' := by rw [D.z'_eq]

public lemma rad_le_R (D : HOffData) (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R) :
    rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ≤ D.R :=
  Nat.le_of_dvd hRpos hR

public lemma F_rad_le_R (D : HOffData)
    (h2 : 2 ≤ (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ))
    (hle : (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤ (D.R : ℝ)) :
    F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      C1 * F (D.R : ℝ) :=
  F_comparison h2 hle

public lemma two_le_rad_aq_mul_bq (D : HOffData) :
    2 ≤ rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) := by
  have ha1 : 0 < D.aq.natAbs := Int.natAbs_pos.mpr (ne_of_gt D.aq_pos)
  have hb1 : 0 < D.bq.natAbs := Int.natAbs_pos.mpr (ne_of_lt D.bq_neg)
  have hprod_ge1 : 1 ≤ D.aq.natAbs * D.bq.natAbs :=
    Nat.succ_le_of_lt (Nat.mul_pos ha1 hb1)
  have hprod_ne1 : D.aq.natAbs * D.bq.natAbs ≠ 1 := by
    intro h
    have haq1 : D.aq.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h
    have hbq1 : D.bq.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left h
    have haq : D.aq = 1 := by
      rcases Int.natAbs_eq D.aq with h' | h'
      · simpa [haq1] using h'
      · rw [haq1] at h'
        linarith [D.aq_pos]
    have hbq : D.bq = -1 := by
      rcases Int.natAbs_eq D.bq with h' | h'
      · rw [hbq1] at h'
        linarith [D.bq_neg]
      · rw [hbq1] at h'
        simpa using h'
    have hs : D.sq = 0 := by
      linarith [D.divided_sum]
    exact D.sq_ne_zero (by rw [hs]; rfl)
  have hprod2 : 2 ≤ D.aq.natAbs * D.bq.natAbs := by omega
  exact two_le_rad_of_two_le hprod2

public lemma absorption_R_quadratic (D : HOffData) {E Cq : ℝ} (hE : 0 < E)
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hC : 1 ≤ Cq) (hR2 : 2 ≤ (D.R : ℝ))
    (hrad : (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      Cq * (D.R : ℝ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      E / (logStar 2 (D.H : ℝ) + 1) ≤ Real.exp (C * F (D.R : ℝ)) := by
  obtain ⟨κ, hκ, h⟩ := D.absorption hE hT heH
  have hrad2 : (2 : ℝ) ≤ (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) := by
    exact_mod_cast D.two_le_rad_aq_mul_bq
  have hU2 : (2 : ℝ) ≤ Cq * (D.R : ℝ) ^ 2 := by
    have hR0 : 0 ≤ (D.R : ℝ) := by linarith
    have hsq : 4 ≤ (D.R : ℝ) ^ 2 := by nlinarith
    nlinarith [hC, hsq]
  have hF1 : F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      C1 * F (Cq * (D.R : ℝ) ^ 2) :=
    F_comparison hrad2 hrad
  have hF2 : F (Cq * (D.R : ℝ) ^ 2) ≤ C2 Cq * F (D.R : ℝ) :=
    F_quadratic_comparison hC hR2
  have hF : F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      (C1 * C2 Cq) * F (D.R : ℝ) := by
    calc
      F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
          C1 * F (Cq * (D.R : ℝ) ^ 2) := hF1
      _ ≤ C1 * (C2 Cq * F (D.R : ℝ)) :=
        mul_le_mul_of_nonneg_left hF2 (le_of_lt C1_pos)
      _ = (C1 * C2 Cq) * F (D.R : ℝ) := by ring
  refine ⟨κ * (C1 * C2 Cq), mul_pos hκ (mul_pos C1_pos (C2_pos hC)), ?_⟩
  have hmono : κ * F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      κ * ((C1 * C2 Cq) * F (D.R : ℝ)) :=
    mul_le_mul_of_nonneg_left hF (le_of_lt hκ)
  have hexp : Real.exp
      (κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
            logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
        Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) ≤
      Real.exp ((κ * (C1 * C2 Cq)) * F (D.R : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have harg : κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
          logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
        Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) =
        κ * F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) := by
      unfold F
      ring
    rw [harg]
    nlinarith [hmono]
  exact le_trans h hexp

public lemma absorption_R (D : HOffData) {E : ℝ} (hE : 0 < E)
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R) :
    ∃ C : ℝ, 0 < C ∧
      E / (logStar 2 (D.H : ℝ) + 1) ≤ Real.exp (C * F (D.R : ℝ)) := by
  have h2 : 2 ≤ (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) := by
    exact_mod_cast D.two_le_rad_aq_mul_bq
  obtain ⟨κ, hκ, h⟩ := D.absorption hE hT heH
  have hle : (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤ (D.R : ℝ) := by
    exact_mod_cast D.rad_le_R hRpos hR
  have hF : F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤ C1 * F (D.R : ℝ) :=
    D.F_rad_le_R h2 hle
  refine ⟨κ * C1, mul_pos hκ C1_pos, ?_⟩
  have hmono : κ * F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      κ * (C1 * F (D.R : ℝ)) :=
    mul_le_mul_of_nonneg_left hF (le_of_lt hκ)
  have hexp : Real.exp
      (κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
            logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
        Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) ≤
      Real.exp ((κ * C1) * F (D.R : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hF' : κ * (logStar 3 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) /
          logStar 2 ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ)) *
        Real.log ((rad ((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) =
        κ * F (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) := by
      unfold F
      ring
    rw [hF']
    nlinarith [hmono]
  exact le_trans h hexp

public lemma logH_bound_of_ratio
    {L S E C R η : ℝ}
    (hL : 0 < L) (hη : 1 / 2 < η)
    (hE : L ^ η ≤ E)
    (hSpos : 0 < S + 1)
    (hS : S + 1 ≤ L ^ (1 - η))
    (hAbs : E / (S + 1) ≤ Real.exp (C * F R)) :
    L ≤ Real.exp ((C / (2 * η - 1)) * F R) := by
  have hδ : 0 < 2 * η - 1 := by linarith
  have hpow1 : 0 < L ^ (1 - η) := Real.rpow_pos_of_pos hL _
  have hpowη : 0 < L ^ η := Real.rpow_pos_of_pos hL _
  have hden : 0 < S + 1 := hSpos
  have hmulE : L ≤ E * L ^ (1 - η) := by
      have h := mul_le_mul_of_nonneg_right hE (le_of_lt hpow1)
      calc
        L = L ^ η * L ^ (1 - η) := by
          rw [← Real.rpow_add hL, show η + (1 - η) = 1 by ring, Real.rpow_one]
        _ ≤ E * L ^ (1 - η) := h
  have hmulS : L ^ η * (S + 1) ≤ L := by
      calc
        L ^ η * (S + 1) ≤ L ^ η * L ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hS (le_of_lt hpowη)
        _ = L := by
          rw [← Real.rpow_add hL, show η + (1 - η) = 1 by ring, Real.rpow_one]
  have hratio : L ^ η / L ^ (1 - η) ≤ E / (S + 1) := by
      rw [div_le_div_iff₀ hpow1 hden]
      calc
        L ^ η * (S + 1) ≤ L := hmulS
        _ ≤ E * L ^ (1 - η) := hmulE
  have hpow : L ^ η / L ^ (1 - η) = L ^ (2 * η - 1) := by
    rw [← Real.rpow_sub hL]
    congr 1
    ring
  have hmain : L ^ (2 * η - 1) ≤ Real.exp (C * F R) := by
    rw [← hpow]
    exact le_trans hratio hAbs
  have hApos : 0 < Real.exp (C * F R) := Real.exp_pos _
  have htake := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hL _)) hmain
    (le_of_lt (inv_pos.mpr hδ))
  have hleft : (L ^ (2 * η - 1)) ^ (1 / (2 * η - 1)) = L := by
    rw [← Real.rpow_mul (le_of_lt hL)]
    have hcoe : (2 * η - 1) * (1 / (2 * η - 1)) = 1 := by
      field_simp [ne_of_gt hδ]
    rw [hcoe, Real.rpow_one]
  have hright : (Real.exp (C * F R)) ^ (1 / (2 * η - 1)) =
      Real.exp ((C / (2 * η - 1)) * F R) := by
    rw [Real.rpow_def_of_pos hApos]
    congr 1
    rw [Real.log_exp]
    field_simp [ne_of_gt hδ]
  have hinv : (2 * η - 1)⁻¹ = 1 / (2 * η - 1) := by rw [one_div]
  rw [hinv] at htake
  rwa [hleft, hright] at htake

public lemma hoff_logH_bound (D : HOffData) {E C η : ℝ}
    (hL : 0 < Real.log (D.H : ℝ)) (hη : 1 / 2 < η)
    (hE : (Real.log (D.H : ℝ)) ^ η ≤ E)
    (hSpos : 0 < logStar 2 (D.H : ℝ) + 1)
    (hS : logStar 2 (D.H : ℝ) + 1 ≤ (Real.log (D.H : ℝ)) ^ (1 - η))
    (hAbs : E / (logStar 2 (D.H : ℝ) + 1) ≤ Real.exp (C * F (D.R : ℝ))) :
    Real.log (D.H : ℝ) ≤ Real.exp ((C / (2 * η - 1)) * F (D.R : ℝ)) :=
  logH_bound_of_ratio hL hη hE hSpos hS hAbs

public lemma hoff_final_of_small (D : HOffData) {E η : ℝ}
    (hEpos : 0 < E)
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R)
    (hη : 1 / 2 < η)
    (hL : 0 < Real.log (D.H : ℝ))
    (hE : (Real.log (D.H : ℝ)) ^ η ≤ E)
    (hSpos : 0 < logStar 2 (D.H : ℝ) + 1)
    (hS : logStar 2 (D.H : ℝ) + 1 ≤ (Real.log (D.H : ℝ)) ^ (1 - η)) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (D.H : ℝ) ≤ Real.exp (C * F (D.R : ℝ)) := by
  obtain ⟨C, hC, hAbs⟩ := D.absorption_R hEpos hT heH hRpos hR
  refine ⟨C / (2 * η - 1), div_pos hC (by linarith), ?_⟩
  exact D.hoff_logH_bound hL hη hE hSpos hS hAbs

public lemma logH_bound_of_power
    {L S E C R δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ)
    (hEdiv : L ^ δ ≤ E / (S + 1))
    (hAbs : E / (S + 1) ≤ Real.exp (C * F R)) :
    L ≤ Real.exp ((C / δ) * F R) := by
  have hmain : L ^ δ ≤ Real.exp (C * F R) := le_trans hEdiv hAbs
  have hApos : 0 < Real.exp (C * F R) := Real.exp_pos _
  have htake := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hL _)) hmain
    (le_of_lt (inv_pos.mpr hδ))
  have hleft : (L ^ δ) ^ (1 / δ) = L := by
    rw [← Real.rpow_mul (le_of_lt hL)]
    have hcoe : δ * (1 / δ) = 1 := by field_simp [ne_of_gt hδ]
    rw [hcoe, Real.rpow_one]
  have hright : (Real.exp (C * F R)) ^ (1 / δ) =
      Real.exp ((C / δ) * F R) := by
    rw [Real.rpow_def_of_pos hApos]
    congr 1
    rw [Real.log_exp]
    field_simp [ne_of_gt hδ]
  have hinv : δ⁻¹ = 1 / δ := by rw [one_div]
  rw [hinv] at htake
  rwa [hleft, hright] at htake

public lemma hoff_final_of_power (D : HOffData) {E δ : ℝ}
    (hEpos : 0 < E)
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R)
    (hL : 0 < Real.log (D.H : ℝ))
    (hδ : 0 < δ)
    (hEdiv : (Real.log (D.H : ℝ)) ^ δ ≤
      E / (logStar 2 (D.H : ℝ) + 1)) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (D.H : ℝ) ≤ Real.exp (C * F (D.R : ℝ)) := by
  obtain ⟨C, hC, hAbs⟩ := D.absorption_R hEpos hT heH hRpos hR
  exact ⟨C / δ, div_pos hC hδ,
    logH_bound_of_power hL hδ hEdiv hAbs⟩

public lemma hoff_final_of_lower_power (D : HOffData) {E η : ℝ}
    (hT : (D.s.natAbs : ℝ) ≤ (D.H : ℝ) / Real.exp E)
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R)
    (hL : 0 < Real.log (D.H : ℝ))
    (hη : 0 < η)
    (hElower : (Real.log (D.H : ℝ)) ^ η ≤ E)
    (hSle : logStar 2 (D.H : ℝ) + 1 ≤
      (Real.log (D.H : ℝ)) ^ (η / 2)) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (D.H : ℝ) ≤ Real.exp (C * F (D.R : ℝ)) := by
  let L := Real.log (D.H : ℝ)
  let S := logStar 2 (D.H : ℝ)
  have hLη : 0 < L ^ η := Real.rpow_pos_of_pos hL _
  have hLhalf : 0 < L ^ (η / 2) := Real.rpow_pos_of_pos hL _
  have hSpos : 0 < S + 1 := by
    have := logStar_pos 2 (D.H : ℝ)
    linarith
  have hEpos : 0 < E := lt_of_lt_of_le hLη hElower
  have hstep1 : L ^ (η / 2) ≤ L ^ η / (S + 1) := by
    have hEq : L ^ (η / 2) = L ^ η / L ^ (η / 2) := by
      rw [← Real.rpow_sub hL]
      congr 1
      ring
    rw [hEq, div_le_div_iff₀ hLhalf hSpos]
    exact mul_le_mul_of_nonneg_left hSle (le_of_lt hLη)
  have hstep2 : L ^ η / (S + 1) ≤ E / (S + 1) :=
    div_le_div_of_nonneg_right hElower (le_of_lt hSpos)
  have hEdiv : L ^ (η / 2) ≤ E / (S + 1) := le_trans hstep1 hstep2
  exact D.hoff_final_of_power (δ := η / 2) hEpos hT heH hRpos hR hL (by linarith) hEdiv

public lemma hoff_final_alphaD (D : HOffData) {τ α η : ℝ} {Df : ℝ → ℝ}
    (hT : (D.s.natAbs : ℝ) ≤
      (D.H : ℝ) / Real.exp (EalphaD τ α Df (D.H : ℝ)))
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hRpos : 0 < D.R)
    (hR : rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) ∣ D.R)
    (hL : 0 < Real.log (D.H : ℝ))
    (hη : 0 < η) (hα : 0 ≤ α)
    (hS1 : 1 ≤ Real.log (Real.log (D.H : ℝ)))
    (hDpos : 0 < Df (D.H : ℝ))
    (hDle : Df (D.H : ℝ) ≤
      (Real.log (D.H : ℝ)) ^ (τ - η))
    (hSle : logStar 2 (D.H : ℝ) + 1 ≤
      (Real.log (D.H : ℝ)) ^ (η / 2)) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (D.H : ℝ) ≤ Real.exp (C * F (D.R : ℝ)) := by
  have hElower : (Real.log (D.H : ℝ)) ^ η ≤
      EalphaD τ α Df (D.H : ℝ) := by
    simpa [EalphaD, mul_assoc] using
      rpow_eta_le_EalphaD (τ := τ) (α := α) (η := η)
        (L := Real.log (D.H : ℝ)) (S := Real.log (Real.log (D.H : ℝ)))
        (D := Df (D.H : ℝ))
        hL hη hα hS1 hDpos hDle
  exact D.hoff_final_of_lower_power hT heH hRpos hR hL hη hElower hSle

public lemma hoff_final_alphaD_quadratic (D : HOffData) {τ α η Cq : ℝ} {Df : ℝ → ℝ}
    (hT : (D.s.natAbs : ℝ) ≤
      (D.H : ℝ) / Real.exp (EalphaD τ α Df (D.H : ℝ)))
    (heH : Real.exp (Real.exp 1) ≤ (D.H : ℝ))
    (hL : 0 < Real.log (D.H : ℝ))
    (hη : 0 < η) (hα : 0 ≤ α)
    (hS1 : 1 ≤ Real.log (Real.log (D.H : ℝ)))
    (hDpos : 0 < Df (D.H : ℝ))
    (hDle : Df (D.H : ℝ) ≤ (Real.log (D.H : ℝ)) ^ (τ - η))
    (hSle : logStar 2 (D.H : ℝ) + 1 ≤
      (Real.log (D.H : ℝ)) ^ (η / 2))
    (hCq : 1 ≤ Cq) (hR2 : 2 ≤ (D.R : ℝ))
    (hrad : (rad (((D.aq.natAbs * D.bq.natAbs : ℕ) : ℤ)) : ℝ) ≤
      Cq * (D.R : ℝ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      Real.log (D.H : ℝ) ≤ Real.exp (C * F (D.R : ℝ)) := by
  let L := Real.log (D.H : ℝ)
  let S := logStar 2 (D.H : ℝ)
  have hElower : L ^ η ≤ EalphaD τ α Df (D.H : ℝ) := by
    simpa [EalphaD, mul_assoc] using
      rpow_eta_le_EalphaD (τ := τ) (α := α) (η := η)
        (L := L) (S := Real.log (Real.log (D.H : ℝ)))
        (D := Df (D.H : ℝ)) hL hη hα hS1 hDpos hDle
  have hEpos : 0 < EalphaD τ α Df (D.H : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hL _) hElower
  have hLη : 0 < L ^ η := Real.rpow_pos_of_pos hL _
  have hLhalf : 0 < L ^ (η / 2) := Real.rpow_pos_of_pos hL _
  have hSpos : 0 < S + 1 := by
    have := logStar_pos 2 (D.H : ℝ)
    linarith
  have hstep1 : L ^ (η / 2) ≤ L ^ η / (S + 1) := by
    have hEq : L ^ (η / 2) = L ^ η / L ^ (η / 2) := by
      rw [← Real.rpow_sub hL]
      congr 1
      ring
    rw [hEq, div_le_div_iff₀ hLhalf hSpos]
    exact mul_le_mul_of_nonneg_left hSle (le_of_lt hLη)
  have hstep2 : L ^ η / (S + 1) ≤
      EalphaD τ α Df (D.H : ℝ) / (S + 1) :=
    div_le_div_of_nonneg_right hElower (le_of_lt hSpos)
  have hEdiv : L ^ (η / 2) ≤
      EalphaD τ α Df (D.H : ℝ) / (S + 1) := le_trans hstep1 hstep2
  obtain ⟨C, hC, hAbs⟩ := D.absorption_R_quadratic hEpos hT heH hCq hR2 hrad
  refine ⟨C / (η / 2), div_pos hC (by linarith), ?_⟩
  exact logH_bound_of_power hL (by linarith) hEdiv hAbs

end HOffData

end FourTermABC
