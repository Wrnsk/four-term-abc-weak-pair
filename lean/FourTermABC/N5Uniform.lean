module

public import FourTermABC.N5Five
public import FourTermABC.ConditionalTripleUniform

/-!
  N5Uniform.lean

  Uniform-constant versions of the `n=5` chain.  The uniform triple
  constant is supplied explicitly; the assembly then returns an
  explicit constant before the tuple.
-/

namespace FourTermABC

/-- Constant version of `logH_bound_of_X_lower`: the output constant is
`C/τ`. -/
public theorem logH_bound_of_X_lower_const
    {H X R : ℕ} {τ C : ℝ}
    (hτ : 0 < τ) (hH : 1 < H) (hC : 0 < C)
    (hExp : Real.exp (Wexp τ (H : ℝ)) ≤ (X : ℝ))
    (hbound : Real.log (X : ℝ) ≤ Real.exp (C * F (R : ℝ))) :
    Real.log (H : ℝ) ≤ Real.exp ((C / τ) * F (R : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hExp
  have hEH_le_logX : Wexp τ (H : ℝ) ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hExp
    simpa [Real.log_exp] using h
  have hEH_le : Wexp τ (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) :=
    le_trans hEH_le_logX hbound
  have hlogHpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hpow : (Real.log (H : ℝ)) ^ τ ≤ Real.exp (C * F (R : ℝ)) := by
    have hsplit : (Real.log (H : ℝ)) ^ τ ≤ Wexp τ (H : ℝ) := by
      dsimp [Wexp]
      calc
        (Real.log (H : ℝ)) ^ τ =
            (Real.log (H : ℝ)) ^ τ * 1 := by ring
        _ ≤ (Real.log (H : ℝ)) ^ τ *
            Real.sqrt (logStar 2 (H : ℝ)) := by
              have hsqrt1 : 1 ≤ Real.sqrt (logStar 2 (H : ℝ)) := by simp
              simpa using mul_le_mul_of_nonneg_left hsqrt1
                (Real.rpow_nonneg hlogHpos.le τ)
    exact le_trans hsplit hEH_le
  have hroot : Real.log (H : ℝ) ≤
      (Real.exp (C * F (R : ℝ))) ^ (1 / τ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hlogHpos.le τ) hpow
      (show 0 ≤ 1 / τ by positivity)
    rw [← Real.rpow_mul hlogHpos.le τ (1 / τ)] at h1
    have hmul : τ * (1 / τ) = 1 := by field_simp [hτ.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  have hroot_eq : (Real.exp (C * F (R : ℝ))) ^ (1 / τ) =
      Real.exp ((C / τ) * F (R : ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hτ.ne']
  rw [hroot_eq] at hroot
  exact hroot

/-- Constant version of `conditional_n5_triple`. -/
public theorem conditional_n5_triple_const
    (Z X Y : ℤ) (R R' : ℕ) {τ C₀ Ctriple : ℝ}
    (hτ0 : 0 < τ) (hHgt1 : 1 < X.natAbs)
    (hsum : -Z + X + Y = 0)
    (hZ : Z ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hZY : IsCoprime Z Y)
    (hZX : IsCoprime Z X)
    (hZXlt : Z.natAbs < X.natAbs)
    (hsmall : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (Wexp τ (X.natAbs : ℝ)))
    (hR2 : 2 ≤ R) (hC₀ : 1 ≤ C₀)
    (hR'eq : (R' : ℝ) = C₀ * (R : ℝ) ^ 2)
    (hH1 : rad (X * Y) ≤ R')
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀))
    (hC₀H : C₀ ≤ (X.natAbs : ℝ))
    (hd1 : (1 : ℝ) ≤ (X.natAbs : ℝ) /
      Real.exp (Wexp τ (X.natAbs : ℝ)))
    (hCtriple : 0 < Ctriple)
    (hboundTriple : ∀ (a b c R' : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) →
      rad ((b * c : ℕ) : ℤ) ≤ R' →
      Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ))) :
    Real.log (X.natAbs : ℝ) ≤
      Real.exp (((Ctriple * C2 C₀) / τ) * F (R : ℝ)) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hc_max,
    hcop_ab, hcop_ac, hcop_bc, hrad_dvd, hbc_eq, ha_eq⟩ :=
    exists_abc_small_Z Z X Y hsum hZ hX hY hXY hZY hZX hZXlt
  have hXle_c : X.natAbs ≤ c := by rw [hc_max]; omega
  have hc1 : 1 < c := lt_of_lt_of_le hHgt1 hXle_c
  have hHpos : 0 < X.natAbs := lt_trans zero_lt_one hHgt1
  have hHle : X.natAbs ≤ c * 1 := by simpa using hXle_c
  have hE : Wexp τ ((X.natAbs : ℝ) / ((1 : ℕ) : ℝ)) ≤
      Wexp τ (X.natAbs : ℝ) := by norm_num
  have hCarg : C₀ ≤ (X.natAbs : ℝ) / ((1 : ℕ) : ℝ) := by simpa using hC₀H
  have hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (Wexp τ (c : ℝ)) := by
    refine W_of_small_pair_of_monotone
      (a := a) (c := c) (g := 1) (H := X.natAbs) (z := Z.natAbs)
      (τ := τ) (C := C₀) ?_ hHpos hHle ?_ hsmall hE hCarg hmono
    · norm_num
    · rw [ha_eq]; simp
  have hW' : (a : ℝ) ≤ (c : ℝ) /
      Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) := by
    simpa [Wexp] using hW
  have hbc_rad : rad ((b * c : ℕ) : ℤ) = rad (X * Y) := by
    have h1 : ((b * c : ℕ) : ℤ) = (((X * Y).natAbs : ℕ) : ℤ) := by
      rw [hbc_eq, Int.natAbs_mul]
    rw [h1, rad_natAbs]
  have hrad_bc : rad ((b * c : ℕ) : ℤ) ≤ R' := by rw [hbc_rad]; exact hH1
  have hlogc : Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ)) :=
    hboundTriple a b c R' ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hW' hrad_bc
  have hR2real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2real : (2 : ℝ) ≤ (R' : ℝ) := by
    rw [hR'eq]
    nlinarith [hC₀, hR2real, sq_nonneg ((R : ℝ) - 1)]
  have hF : F (R' : ℝ) ≤ C2 C₀ * F (R : ℝ) := by
    rw [hR'eq]
    exact F_quadratic_comparison hC₀ hR2real
  have hbound2 : Real.log (c : ℝ) ≤
      Real.exp ((Ctriple * C2 C₀) * F (R : ℝ)) := by
    have hexp : Real.exp (Ctriple * F (R' : ℝ)) ≤
        Real.exp ((Ctriple * C2 C₀) * F (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hF (le_of_lt hCtriple)
      nlinarith
    exact le_trans hlogc hexp
  have hCq : 0 < Ctriple * C2 C₀ := mul_pos hCtriple (C2_pos hC₀)
  have hExpX : Real.exp (Wexp τ (X.natAbs : ℝ)) ≤ (X.natAbs : ℝ) := by
    have h := hd1
    rw [le_div_iff₀ (Real.exp_pos _)] at h
    simpa using h
  have hXle_c_real : (X.natAbs : ℝ) ≤ (c : ℝ) := by exact_mod_cast hXle_c
  have hlogX_le : Real.log (X.natAbs : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by positivity) hXle_c_real
  exact logH_bound_of_X_lower_const hτ0 hHgt1 hCq hExpX
    (le_trans hlogX_le hbound2)

end FourTermABC
