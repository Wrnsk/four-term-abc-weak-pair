module

public import FourTermABC.N5TupleAlphaD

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

end HOffData

end FourTermABC
