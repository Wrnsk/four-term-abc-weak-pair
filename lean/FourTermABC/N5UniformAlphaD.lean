module

public import FourTermABC.N5Five
public import FourTermABC.N5WD
public import FourTermABC.ConditionalTripleAlphaD

/-!
  N5UniformAlphaD.lean

  Uniform divided-triple assembly for the `(α,D)` scale.
-/

namespace FourTermABC

/-- Constant version of the divided-triple assembly for `(α,D)`. -/
public theorem conditional_n5_triple_const_alpha_D
    (Z X Y : ℤ) (R R' : ℕ) {τ α η C₀ Ctriple Ccmp : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hητ : η < τ)
    (hHgt1 : 1 < X.natAbs)
    (hsum : -Z + X + Y = 0)
    (hZ : Z ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hZY : IsCoprime Z Y)
    (hZX : IsCoprime Z X)
    (hZXlt : Z.natAbs < X.natAbs)
    (hsmall : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (EalphaD τ α D (X.natAbs : ℝ)))
    (hR2 : 2 ≤ R)
    (hCcmp : 0 < Ccmp)
    (hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ))
    (hH1 : rad (X * Y) ≤ R')
    (hmono : MonotoneOn (GalphaD τ α D) (Set.Ici C₀))
    (hC₀H : C₀ ≤ (X.natAbs : ℝ))
    (hC0X : C0 ≤ (X.natAbs : ℝ))
    (hd1 : (1 : ℝ) ≤ (X.natAbs : ℝ) /
      Real.exp (EalphaD τ α D (X.natAbs : ℝ)))
    (hCtriple : 0 < Ctriple)
    (hboundTriple : ∀ (a b c R' : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp
        (((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α) /
          D (c : ℝ)) →
      rad ((b * c : ℕ) : ℤ) ≤ R' →
      Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ)))
    (hDposX : 0 < D (X.natAbs : ℝ))
    (hbudgetX : Real.log (D (X.natAbs : ℝ)) ≤
      (τ - η) * Real.log (Real.log (X.natAbs : ℝ)))
    (hLpos : 0 < Real.log (X.natAbs : ℝ))
    (hS1 : 1 ≤ Real.log (Real.log (X.natAbs : ℝ))) :
    Real.log (X.natAbs : ℝ) ≤
      Real.exp (((Ctriple * Ccmp) / η) * F (R : ℝ)) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hc_max,
    hcop_ab, hcop_ac, hcop_bc, hrad_dvd, hbc_eq, ha_eq⟩ :=
    exists_abc_small_Z Z X Y hsum hZ hX hY hXY hZY hZX hZXlt
  have hXle_c : X.natAbs ≤ c := by rw [hc_max]; omega
  have hc1 : 1 < c := lt_of_lt_of_le hHgt1 hXle_c
  have hHpos : 0 < X.natAbs := lt_trans zero_lt_one hHgt1
  have hHle : X.natAbs ≤ c * 1 := by simpa using hXle_c
  have hE : EalphaD τ α D ((X.natAbs : ℝ) / ((1 : ℕ) : ℝ)) ≤
      EalphaD τ α D (X.natAbs : ℝ) := by norm_num
  have hCarg : C₀ ≤ (X.natAbs : ℝ) / ((1 : ℕ) : ℝ) := by simpa using hC₀H
  have hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (EalphaD τ α D (c : ℝ)) := by
    refine G_of_small_pair_of_monotone
      (E := EalphaD τ α D) (a := a) (c := c) (g := 1)
      (H := X.natAbs) (z := Z.natAbs) (C := C₀) ?_ hHpos hHle ?_ hsmall hE hCarg hmono
    · norm_num
    · rw [ha_eq]; simp
  have hC0c : C0 ≤ (c : ℝ) := by
    have hXc : (X.natAbs : ℝ) ≤ (c : ℝ) := by exact_mod_cast hXle_c
    exact le_trans hC0X hXc
  have hstar : logStar 2 (c : ℝ) = Real.log (Real.log (c : ℝ)) :=
    logStar_two_eq_log_log_of_C0_le hC0c
  have hbc_rad : rad ((b * c : ℕ) : ℤ) = rad (X * Y) := by
    have h1 : ((b * c : ℕ) : ℤ) = (((X * Y).natAbs : ℕ) : ℤ) := by
      rw [hbc_eq, Int.natAbs_mul]
    rw [h1, rad_natAbs]
  have hrad_bc : rad ((b * c : ℕ) : ℤ) ≤ R' := by rw [hbc_rad]; exact hH1
  have hWc : (a : ℝ) ≤ (c : ℝ) / Real.exp
      (((Real.log (c : ℝ)) ^ τ * (logStar 2 (c : ℝ)) ^ α) /
        D (c : ℝ)) := by
    simpa [EalphaD, hstar, div_eq_mul_inv, mul_assoc] using hW
  have hlogc : Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ)) :=
    hboundTriple a b c R' ha hb hc hc1 hcop_ab hcop_ac hcop_bc hab hWc hrad_bc
  have hF : F (R' : ℝ) ≤ Ccmp * F (R : ℝ) := hFcomp
  have hbound2 : Real.log (c : ℝ) ≤
      Real.exp ((Ctriple * Ccmp) * F (R : ℝ)) := by
    have hexp : Real.exp (Ctriple * F (R' : ℝ)) ≤
        Real.exp ((Ctriple * Ccmp) * F (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hF (le_of_lt hCtriple)
      nlinarith
    exact le_trans hlogc hexp
  have hXle_c_real : (X.natAbs : ℝ) ≤ (c : ℝ) := by exact_mod_cast hXle_c
  have hlogX_le : Real.log (X.natAbs : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by positivity) hXle_c_real
  have hExpX : Real.exp (EalphaD τ α D (X.natAbs : ℝ)) ≤
      (X.natAbs : ℝ) := by
    have h := hd1
    rw [le_div_iff₀ (Real.exp_pos _)] at h
    simpa using h
  have hDleX : D (X.natAbs : ℝ) ≤
      (Real.log (X.natAbs : ℝ)) ^ (τ - η) := by
    calc
      D (X.natAbs : ℝ) = Real.exp (Real.log (D (X.natAbs : ℝ))) :=
        (Real.exp_log hDposX).symm
      _ ≤ Real.exp ((τ - η) * Real.log (Real.log (X.natAbs : ℝ))) :=
        Real.exp_le_exp.mpr hbudgetX
      _ = (Real.log (X.natAbs : ℝ)) ^ (τ - η) := by
        rw [Real.rpow_def_of_pos hLpos (τ - η)]
        congr 1
        ring
  exact logH_bound_of_EalphaD_lower
    (H := X.natAbs) (X := c) (R := R) (D := D)
    (τ := τ) (α := α) (η := η) (C := Ctriple * Ccmp)
    hη0 hα0 hLpos hS1 hDposX hDleX
    (le_trans hExpX hXle_c_real) hbound2

end FourTermABC
