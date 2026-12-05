module

public import FourTermABC.N5Basic
public import FourTermABC.Radical
import Mathlib.Tactic

/-!
  N5Triple.lean

  Stage 2 of the `n = 5` plan (`notes/22_lean_n5_plan.md`): a zero-sum
  triple of integers has one absolute value equal to the sum of the
  other two, and hence produces a natural triple `a + b = c` with
  `c = max (max |x| |y|) |z|`.
-/

namespace FourTermABC

/-- For a zero-sum triple `x + y + z = 0`, one of the three absolute
values is the sum of the other two. -/
public lemma natAbs_eq_add_of_add_eq_zero {x y z : ℤ}
    (h : x + y + z = 0) :
    x.natAbs = y.natAbs + z.natAbs ∨
    y.natAbs = x.natAbs + z.natAbs ∨
    z.natAbs = x.natAbs + y.natAbs := by
  rcases Int.eq_nat_or_neg x with ⟨a, ha | ha⟩ <;>
  rcases Int.eq_nat_or_neg y with ⟨b, hb | hb⟩ <;>
  rcases Int.eq_nat_or_neg z with ⟨c, hc | hc⟩ <;>
  rw [ha, hb, hc] at h ⊢ <;>
  simp only [Int.natAbs_natCast, Int.natAbs_neg] at h ⊢ <;>
  omega

/-- A zero-sum triple of nonzero integers produces a natural triple
`a + b = c` with `c` the maximum of the three absolute values. -/
public theorem exists_abc_of_add_eq_zero {x y z : ℤ}
    (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = max (max x.natAbs y.natAbs) z.natAbs ∧
      a * b * c = (x * y * z).natAbs := by
  have hdisj := natAbs_eq_add_of_add_eq_zero h
  rcases hdisj with hx' | hy' | hz'
  · refine ⟨y.natAbs, z.natAbs, x.natAbs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hy
    · exact Int.natAbs_pos.mpr hz
    · exact Int.natAbs_pos.mpr hx
    · omega
    · omega
    · rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
  · refine ⟨x.natAbs, z.natAbs, y.natAbs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hx
    · exact Int.natAbs_pos.mpr hz
    · exact Int.natAbs_pos.mpr hy
    · omega
    · omega
    · rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
  · refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.natAbs_pos.mpr hx
    · exact Int.natAbs_pos.mpr hy
    · exact Int.natAbs_pos.mpr hz
    · omega
    · omega
    · rw [Int.natAbs_mul, Int.natAbs_mul]

/-- Division by `d = gcd z x`: the divided triple is pairwise coprime
and still sums to zero. -/
public theorem exists_coprime_triple
    (z x : ℤ) (hz : z ≠ 0) (hx : x ≠ 0) (hne : z ≠ x) :
    ∃ Z X Y : ℤ,
      Z ≠ 0 ∧ X ≠ 0 ∧ Y ≠ 0 ∧
      -Z + X + Y = 0 ∧
      IsCoprime Z X ∧ IsCoprime Z Y ∧ IsCoprime X Y ∧
      ∃ g : ℕ, 0 < g ∧ z = Z * (g : ℤ) ∧ x = X * (g : ℤ) ∧
        z - x = Y * (g : ℤ) := by
  obtain ⟨g, Z, X, hg, hcop, hz_eq, hx_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left x hz)
  have hZne : Z ≠ 0 := by
    intro hZ
    apply hz
    rw [hz_eq, hZ]
    simp
  have hXne : X ≠ 0 := by
    intro hX
    apply hx
    rw [hx_eq, hX]
    simp
  have hYne : Z - X ≠ 0 := by
    intro hY
    apply hne
    have hZX : Z = X := by omega
    rw [hz_eq, hx_eq, hZX]
  have hcopZX : IsCoprime Z X := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcopZY : IsCoprime Z (Z - X) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : Z.gcd (Z - X) = Z.gcd X := by
      rw [show Z - X = -X + 1 * Z by ring]
      rw [Int.gcd_add_mul_right_right]
      rw [Int.gcd_neg]
    rw [h1, hcop]
  have hcopXY : IsCoprime X (Z - X) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : X.gcd (Z - X) = X.gcd Z := by
      rw [show Z - X = Z + (-1) * X by ring]
      rw [Int.gcd_add_mul_right_right]
    rw [h1, Int.gcd_comm, hcop]
  exact ⟨Z, X, Z - X, hZne, hXne, hYne, by ring,
    hcopZX, hcopZY, hcopXY, g, hg, hz_eq, hx_eq, by
      rw [hz_eq, hx_eq]
      ring⟩

/-- The radical of the natural triple divides `rad (Z * X * Y)`. -/
public theorem rad_abc_dvd_of_coprime_triple
    (Z X Y : ℤ) (hsum : -Z + X + Y = 0)
    (hZ : Z ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      rad ((a * b * c : ℕ) : ℤ) ∣ rad (Z * X * Y) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, _hc, hprod⟩ :=
    exists_abc_of_add_eq_zero hsum (by simpa using hZ) hX hY
  have hprod' : a * b * c = (Z * X * Y).natAbs := by
    rw [hprod]
    rw [show (-Z) * X * Y = -(Z * X * Y) by ring, Int.natAbs_neg]
  have hrad_eq : rad ((a * b * c : ℕ) : ℤ) = rad (Z * X * Y) := by
    rw [hprod']
    exact rad_natAbs (Z * X * Y)
  refine ⟨a, b, c, ha, hb, hc, hab, ?_⟩
  rw [hrad_eq]

/-- Stage 4: the radical of the triple obtained from `z, x, z-x` divides
`rad (z * x * (z - x))`. -/
public theorem exists_abc_rad_dvd
    (z x : ℤ) (hz : z ≠ 0) (hx : x ≠ 0) (hne : z ≠ x) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      rad ((a * b * c : ℕ) : ℤ) ∣ rad (z * x * (z - x)) := by
  obtain ⟨Z, X, Y, hZ, hX, hY, hsum, _hZX, _hZY, _hXY,
    g, _hg, hz_eq, hx_eq, hzx_eq⟩ :=
    exists_coprime_triple z x hz hx hne
  obtain ⟨a, b, c, ha, hb, hc, hab, hradZ⟩ :=
    rad_abc_dvd_of_coprime_triple Z X Y hsum hZ hX hY
  have hdvd_int : (Z * X * Y) ∣ (z * x * (z - x)) := by
    refine ⟨(g : ℤ) ^ 3, ?_⟩
    rw [hzx_eq, hz_eq, hx_eq]
    ring
  have hdvd_nat : (Z * X * Y).natAbs ∣ (z * x * (z - x)).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hne_nat : (z * x * (z - x)).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero hz hx) (sub_ne_zero.mpr hne)
  have hrad_dvd : rad (((Z * X * Y).natAbs : ℕ) : ℤ) ∣
      rad (((z * x * (z - x)).natAbs : ℕ) : ℤ) :=
    rad_nat_dvd_rad_nat hdvd_nat hne_nat
  rw [rad_natAbs, rad_natAbs] at hrad_dvd
  exact ⟨a, b, c, ha, hb, hc, hab, dvd_trans hradZ hrad_dvd⟩

/-- If `a * b * c = |Z * X * Y|`, then `rad (a*b*c) ∣ rad (Z*X*Y)`. -/
private lemma rad_dvd_of_natAbs_prod {a b c : ℕ} {Z X Y : ℤ}
    (hprod : a * b * c = (Z * X * Y).natAbs) :
    rad ((a * b * c : ℕ) : ℤ) ∣ rad (Z * X * Y) := by
  rw [hprod, rad_natAbs]

/-- Stage 5a: a pairwise coprime natural triple `a + b = c` whose
radical divides `rad (Z * X * Y)`, built directly from the zero-sum
triple. -/
public theorem exists_abc_rad_dvd_coprime
    (Z X Y : ℤ) (hsum : -Z + X + Y = 0)
    (hZ : Z ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hZY : IsCoprime Z Y) (hZX : IsCoprime Z X) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = max (max Z.natAbs X.natAbs) Y.natAbs ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      rad ((a * b * c : ℕ) : ℤ) ∣ rad (Z * X * Y) := by
  have hXYn : Nat.Coprime X.natAbs Y.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hXY
  have hZYn : Nat.Coprime Z.natAbs Y.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hZY
  have hZXn : Nat.Coprime Z.natAbs X.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hZX
  rcases natAbs_eq_add_of_add_eq_zero hsum with h | h | h
  · refine ⟨X.natAbs, Y.natAbs, Z.natAbs, ?_, ?_, ?_, ?_, ?_,
      hXYn, hZXn.symm, hZYn.symm, ?_⟩
    · exact Int.natAbs_pos.mpr hX
    · exact Int.natAbs_pos.mpr hY
    · exact Int.natAbs_pos.mpr hZ
    · omega
    · omega
    · apply rad_dvd_of_natAbs_prod
      rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
  · refine ⟨Z.natAbs, Y.natAbs, X.natAbs, ?_, ?_, ?_, ?_, ?_,
      hZYn, hZXn, hXYn.symm, ?_⟩
    · exact Int.natAbs_pos.mpr hZ
    · exact Int.natAbs_pos.mpr hY
    · exact Int.natAbs_pos.mpr hX
    · omega
    · omega
    · apply rad_dvd_of_natAbs_prod
      rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
  · refine ⟨Z.natAbs, X.natAbs, Y.natAbs, ?_, ?_, ?_, ?_, ?_,
      hZXn, hZYn, hXYn, ?_⟩
    · exact Int.natAbs_pos.mpr hZ
    · exact Int.natAbs_pos.mpr hX
    · exact Int.natAbs_pos.mpr hY
    · omega
    · omega
    · apply rad_dvd_of_natAbs_prod
      rw [Int.natAbs_mul, Int.natAbs_mul]

/-- Stage 5a with the missing `H ≤ c * d` arithmetic: for a zero-sum
triple `z + x + w = 0` (represented as `-Z + X + Y = 0` after dividing
by `d = gcd(z,x)`), the absolute value of the distinguished term `x` is
at most `c * d`, where `c` is the maximum of the divided triple. -/
public theorem exists_abc_rad_dvd_coprime_H_le
    (z x : ℤ) (hz : z ≠ 0) (hx : x ≠ 0) (hne : z ≠ x) :
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      rad ((a * b * c : ℕ) : ℤ) ∣ rad (z * x * (z - x)) ∧
      x.natAbs ≤ c * g ∧ g ≤ z.natAbs := by
  obtain ⟨Z, X, Y, hZ, hX, hY, hsum, hZX, hZY, hXY,
    g, hg, hz_eq, hx_eq, hzx_eq⟩ :=
    exists_coprime_triple z x hz hx hne
  obtain ⟨a, b, c, ha, hb, hc, hab, hc_eq, hcop_ab, hcop_ac, hcop_bc,
    hrad⟩ :=
    exists_abc_rad_dvd_coprime Z X Y hsum hZ hX hY hXY hZY hZX
  have hdvd_int : (Z * X * Y) ∣ (z * x * (z - x)) := by
    refine ⟨(g : ℤ) ^ 3, ?_⟩
    rw [hzx_eq, hz_eq, hx_eq]
    ring
  have hdvd_nat : (Z * X * Y).natAbs ∣ (z * x * (z - x)).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hne_nat : (z * x * (z - x)).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero hz hx) (sub_ne_zero.mpr hne)
  have hrad_dvd : rad (((Z * X * Y).natAbs : ℕ) : ℤ) ∣
      rad (((z * x * (z - x)).natAbs : ℕ) : ℤ) :=
    rad_nat_dvd_rad_nat hdvd_nat hne_nat
  rw [rad_natAbs, rad_natAbs] at hrad_dvd
  have hxabs : x.natAbs = X.natAbs * g := by
    rw [hx_eq, Int.natAbs_mul, Int.natAbs_natCast]
  have hXle : X.natAbs ≤ c := by
    rw [hc_eq]
    omega
  have hgle : g ≤ z.natAbs := by
    rw [hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left g (Int.natAbs_pos.mpr hZ)
  refine ⟨a, b, c, g, ha, hb, hc, hab, hcop_ab, hcop_ac, hcop_bc,
    dvd_trans hrad hrad_dvd, ?_, hgle⟩
  rw [hxabs]
  exact Nat.mul_le_mul_right g hXle

/-- Variant of `exists_abc_rad_dvd_coprime` where the distinguished
term `Z` is known to be smaller than `X`; then the returned small term
`a` is exactly `Z.natAbs`.  This is the form needed for the
power-saving/W transfer. -/
public theorem exists_abc_small_Z
    (Z X Y : ℤ) (hsum : -Z + X + Y = 0)
    (hZ : Z ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hZY : IsCoprime Z Y) (hZX : IsCoprime Z X)
    (hZXlt : Z.natAbs < X.natAbs) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      c = max (max Z.natAbs X.natAbs) Y.natAbs ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      rad ((a * b * c : ℕ) : ℤ) ∣ rad (Z * X * Y) ∧
      b * c = X.natAbs * Y.natAbs ∧
      a = Z.natAbs := by
  have hXYn : Nat.Coprime X.natAbs Y.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hXY
  have hZYn : Nat.Coprime Z.natAbs Y.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hZY
  have hZXn : Nat.Coprime Z.natAbs X.natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hZX
  rcases natAbs_eq_add_of_add_eq_zero hsum with h | h | h
  · omega
  · refine ⟨Z.natAbs, Y.natAbs, X.natAbs, ?_, ?_, ?_, ?_, ?_,
      hZYn, hZXn, hXYn.symm, ?_, ?_, rfl⟩
    · exact Int.natAbs_pos.mpr hZ
    · exact Int.natAbs_pos.mpr hY
    · exact Int.natAbs_pos.mpr hX
    · omega
    · omega
    · apply rad_dvd_of_natAbs_prod
      rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
    · ring
  · refine ⟨Z.natAbs, X.natAbs, Y.natAbs, ?_, ?_, ?_, ?_, ?_,
      hZXn, hZYn, hXYn, ?_, ?_, rfl⟩
    · exact Int.natAbs_pos.mpr hZ
    · exact Int.natAbs_pos.mpr hX
    · exact Int.natAbs_pos.mpr hY
    · omega
    · omega
    · apply rad_dvd_of_natAbs_prod
      rw [Int.natAbs_mul, Int.natAbs_mul]
    · rfl

end FourTermABC
