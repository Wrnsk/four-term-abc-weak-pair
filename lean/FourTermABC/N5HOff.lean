module

public import FourTermABC.N5TupleAlphaD
public import Mathlib.RingTheory.EuclideanDomain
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

namespace HOffData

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

end HOffData

end FourTermABC
