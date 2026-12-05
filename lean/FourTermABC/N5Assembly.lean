module

public import FourTermABC.N5W
public import FourTermABC.N5WDeriv
public import FourTermABC.ConditionalN5T
public import FourTermABC.QuadraticComparison

/-!
  N5Assembly.lean

  Divided-triple assembly for the conditional `n = 5` theorem with the
  weak pair condition.  The remaining inputs are the quadratic radical
  estimate H1_2 and the monotonicity of `Wscale τ`.
-/

namespace FourTermABC

/-- Conditional `n = 5` bound on the divided triple.

The hypotheses are:
* `-Z + X + Y = 0`, `Z,X,Y ≠ 0`, pairwise coprime;
* `Z.natAbs < X.natAbs` (the maximal term is `X`);
* the weak pair condition `Z.natAbs ≤ T(X.natAbs)`;
* `H1_2` in the form `rad(Z*X*Y) ≤ R'`, `R' = C₀ R²`;
* monotonicity of `Wscale τ` and `C ≤ X.natAbs`.
-/
public theorem conditional_n5_triple
    (Z X Y : ℤ) (R R' : ℕ) {τ C₀ : ℝ}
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
      Real.exp (Wexp τ (X.natAbs : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (X.natAbs : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hc_max,
    hcop_ab, hcop_ac, hcop_bc, hrad_dvd, hbc_eq, ha_eq⟩ :=
    exists_abc_small_Z Z X Y hsum hZ hX hY hXY hZY hZX hZXlt
  have hXle_c : X.natAbs ≤ c := by
    rw [hc_max]
    omega
  have hc1 : 1 < c := lt_of_lt_of_le hHgt1 hXle_c
  have hHpos : 0 < X.natAbs := lt_trans zero_lt_one hHgt1
  have hHle : X.natAbs ≤ c * 1 := by simpa using hXle_c
  have hHnonneg : (0 : ℝ) ≤ (X.natAbs : ℝ) := by positivity
  have hCnonneg : (0 : ℝ) ≤ C₀ := le_trans zero_le_one hC₀
  have hE : Wexp τ ((X.natAbs : ℝ) / ((1 : ℕ) : ℝ)) ≤
      Wexp τ (X.natAbs : ℝ) := by norm_num
  have hCarg : C₀ ≤ (X.natAbs : ℝ) / ((1 : ℕ) : ℝ) := by simpa using hC₀H
  have hW : (a : ℝ) ≤
      (c : ℝ) / Real.exp (Wexp τ (c : ℝ)) := by
    refine W_of_small_pair_of_monotone
      (a := a) (c := c) (g := 1) (H := X.natAbs) (z := Z.natAbs)
      (τ := τ) (C := C₀) ?_ hHpos hHle ?_ hsmall hE hCarg hmono
    · norm_num
    · rw [ha_eq]
      simp
  have hW' : (a : ℝ) ≤ (c : ℝ) /
      Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) := by
    simpa [Wexp] using hW
  have hbc_rad : rad ((b * c : ℕ) : ℤ) = rad (X * Y) := by
    have h1 : ((b * c : ℕ) : ℤ) = (((X * Y).natAbs : ℕ) : ℤ) := by
      rw [hbc_eq, Int.natAbs_mul]
    rw [h1, rad_natAbs]
  have hrad_bc : rad ((b * c : ℕ) : ℤ) ≤ R' := by
    rw [hbc_rad]
    exact hH1
  have hR2real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2real : (2 : ℝ) ≤ (R' : ℝ) := by
    rw [hR'eq]
    nlinarith [hC₀, hR2real, sq_nonneg ((R : ℝ) - 1)]
  have hR'2 : 2 ≤ R' := by exact_mod_cast hR'2real
  obtain ⟨C₁, hC₁, hlogc⟩ :=
    conditional_triple_bound a b c R' hτ0 hR'2 ha hb hc hc1
      hcop_ab hcop_ac hcop_bc hab hW' hrad_bc
  have hF : F (R' : ℝ) ≤ C2 C₀ * F (R : ℝ) := by
    rw [hR'eq]
    exact F_quadratic_comparison hC₀ hR2real
  have hbound2 : Real.log (c : ℝ) ≤
      Real.exp ((C₁ * C2 C₀) * F (R : ℝ)) := by
    have hexp : Real.exp (C₁ * F (R' : ℝ)) ≤
        Real.exp ((C₁ * C2 C₀) * F (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hF (le_of_lt hC₁)
      nlinarith
    exact le_trans hlogc hexp
  have hCfinal : 0 < C₁ * C2 C₀ := mul_pos hC₁ (C2_pos hC₀)
  exact conditional_n5_log_T (d := 1) hτ0 hHgt1 hc (by norm_num) hCfinal
    (by simpa using hXle_c) (by simpa using hd1) hbound2

end FourTermABC
