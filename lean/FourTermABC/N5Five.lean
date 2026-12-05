module

public import FourTermABC.N5Assembly
public import FourTermABC.N5WDeriv
public import FourTermABC.N5Triple

/-!
  N5Five.lean

  Wrapper from a small pair `(z, x₀)` to the divided-triple assembly.
  The final return uses the lower bound `exp(Wexp H) ≤ X` proved in
  `N5W.exp_Wexp_le_of_g_small`; it avoids estimating `log g` directly.
-/

namespace FourTermABC

/-- If `exp(Wexp τ H) ≤ X` and `log X ≤ exp(C F R)`, then
`log H ≤ exp((C/τ) F R)`. -/
public theorem logH_bound_of_X_lower
    {H X R : ℕ} {τ C : ℝ}
    (hτ : 0 < τ) (hH : 1 < H) (hC : 0 < C)
    (hExp : Real.exp (Wexp τ (H : ℝ)) ≤ (X : ℝ))
    (hbound : Real.log (X : ℝ) ≤ Real.exp (C * F (R : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hExp
  have hEH_le_logX : Wexp τ (H : ℝ) ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hExp
    simpa [Real.log_exp] using h
  have hEH_le : Wexp τ (H : ℝ) ≤ Real.exp (C * F (R : ℝ)) :=
    le_trans hEH_le_logX hbound
  have hlogHpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hsqrt1 : 1 ≤ Real.sqrt (logStar 2 (H : ℝ)) := by simp
  have hpow : (Real.log (H : ℝ)) ^ τ ≤ Real.exp (C * F (R : ℝ)) := by
    have hsplit : (Real.log (H : ℝ)) ^ τ ≤ Wexp τ (H : ℝ) := by
      dsimp [Wexp]
      calc
        (Real.log (H : ℝ)) ^ τ =
            (Real.log (H : ℝ)) ^ τ * 1 := by ring
        _ ≤ (Real.log (H : ℝ)) ^ τ *
            Real.sqrt (logStar 2 (H : ℝ)) := by
              gcongr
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
  refine ⟨C / τ, div_pos hC hτ, ?_⟩
  rw [hroot_eq] at hroot
  exact hroot

/-- Conditional `n = 5` bound from a small pair. -/
public theorem conditional_n5_pair
    (z x₀ : ℤ) (H R R' : ℕ) {τ C₀ : ℝ}
    (hτ0 : 0 < τ) (hHgt1 : 1 < H)
    (hz : z ≠ 0) (hx₀ : x₀ ≠ 0) (hne : z ≠ x₀)
    (hx₀H : x₀.natAbs = H)
    (hsmall : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hsmall_lt : z.natAbs < H)
    (hR2 : 2 ≤ R) (hC₀ : 1 ≤ C₀)
    (hR'eq : (R' : ℝ) = C₀ * (R : ℝ) ^ 2)
    (hH1 : rad (x₀ * (z - x₀)) ≤ R')
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀))
    (hC₀exp : C₀ ≤ Real.exp (Wexp τ (H : ℝ)))
    (hC0exp : C0 ≤ Real.exp (Wexp τ (H : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧
      Real.log (H : ℝ) ≤ Real.exp (C' * F (R : ℝ)) := by
  obtain ⟨Z, X, Y, hZ, hX, hY, hsum, hZX, hZY, hXY,
    g, hg, hz_eq, hx_eq, hzx_eq⟩ :=
    exists_coprime_triple z x₀ hz hx₀ hne
  have hgle : g ≤ z.natAbs := by
    rw [hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left g (Int.natAbs_pos.mpr hZ)
  have hgsmall : (g : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) :=
    le_trans (by exact_mod_cast hgle) hsmall
  have hXg : X.natAbs * g = H := by
    rw [← hx₀H, hx_eq, Int.natAbs_mul, Int.natAbs_natCast]
  have hXleH : X.natAbs ≤ H := by
    rw [← hXg]
    exact Nat.le_mul_of_pos_right X.natAbs hg
  have hExpH_le_X : Real.exp (Wexp τ (H : ℝ)) ≤ (X.natAbs : ℝ) :=
    exp_Wexp_le_of_g_small hg hXg hgsmall
  have hC₀X : C₀ ≤ (X.natAbs : ℝ) := le_trans hC₀exp hExpH_le_X
  have hC₀H : C₀ ≤ (H : ℝ) := le_trans hC₀X (by exact_mod_cast hXleH)
  have hC0X : C0 ≤ (X.natAbs : ℝ) := le_trans hC0exp hExpH_le_X
  have hC0H : C0 ≤ (H : ℝ) := le_trans hC0X (by exact_mod_cast hXleH)
  have hXleH' : (X.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast hXleH
  have hE : Wexp τ (X.natAbs : ℝ) ≤ Wexp τ (H : ℝ) :=
    Wexp_monotoneOn hτ0 (by exact hC0X) (by exact hC0H) hXleH'
  have hsmall_Z : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (Wexp τ (X.natAbs : ℝ)) := by
    have hsmall' : (z.natAbs : ℝ) ≤
        (x₀.natAbs : ℝ) / Real.exp (Wexp τ (x₀.natAbs : ℝ)) := by
      simpa [hx₀H] using hsmall
    have hE' : Wexp τ (X.natAbs : ℝ) ≤ Wexp τ (x₀.natAbs : ℝ) := by
      simpa [hx₀H] using hE
    exact small_after_division hg hz_eq hx_eq hsmall' hE'
  have hzx : Z.natAbs < X.natAbs := by
    have h : Z.natAbs * g < X.natAbs * g := by
      calc
        Z.natAbs * g = z.natAbs := by
          rw [hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
        _ < H := hsmall_lt
        _ = X.natAbs * g := hXg.symm
    exact (Nat.mul_lt_mul_right hg).mp h
  have hrad_dvd : rad (Z * X * Y) ∣ rad (z * x₀ * (z - x₀)) := by
    have hdvd_int : (Z * X * Y) ∣ (z * x₀ * (z - x₀)) := by
      refine ⟨(g : ℤ) ^ 3, ?_⟩
      rw [hzx_eq, hz_eq, hx_eq]
      ring
    have hdvd_nat : (Z * X * Y).natAbs ∣ (z * x₀ * (z - x₀)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hne_nat : (z * x₀ * (z - x₀)).natAbs ≠ 0 := by
      apply Int.natAbs_ne_zero.mpr
      exact mul_ne_zero (mul_ne_zero hz hx₀) (sub_ne_zero.mpr hne)
    have h := rad_nat_dvd_rad_nat hdvd_nat hne_nat
    rw [rad_natAbs, rad_natAbs] at h
    exact h
  have hH1XY : rad (X * Y) ≤ R' := by
    have hdvd_int : (X * Y) ∣ (x₀ * (z - x₀)) := by
      refine ⟨(g : ℤ) ^ 2, ?_⟩
      rw [hzx_eq, hx_eq]
      ring
    have hdvd_nat : (X * Y).natAbs ∣ (x₀ * (z - x₀)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hne_nat : (x₀ * (z - x₀)).natAbs ≠ 0 := by
      apply Int.natAbs_ne_zero.mpr
      exact mul_ne_zero hx₀ (sub_ne_zero.mpr hne)
    have h := rad_nat_dvd_rad_nat hdvd_nat hne_nat
    rw [rad_natAbs, rad_natAbs] at h
    exact le_trans (Nat.le_of_dvd (rad_pos (x₀ * (z - x₀))) h) hH1
  have hlogX_ge : Wexp τ (H : ℝ) ≤ Real.log (X.natAbs : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hExpH_le_X
    simpa [Real.log_exp] using h
  have hWX_le_logX : Wexp τ (X.natAbs : ℝ) ≤ Real.log (X.natAbs : ℝ) :=
    le_trans hE hlogX_ge
  have hXpos : (0 : ℝ) < (X.natAbs : ℝ) := by positivity
  have hexpX_le : Real.exp (Wexp τ (X.natAbs : ℝ)) ≤ (X.natAbs : ℝ) := by
    calc
      Real.exp (Wexp τ (X.natAbs : ℝ)) ≤
          Real.exp (Real.log (X.natAbs : ℝ)) := Real.exp_le_exp.mpr hWX_le_logX
      _ = (X.natAbs : ℝ) := Real.exp_log hXpos
  have hd1 : (1 : ℝ) ≤ (X.natAbs : ℝ) /
      Real.exp (Wexp τ (X.natAbs : ℝ)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    simpa using hexpX_le
  have hXgt1 : 1 < X.natAbs := by
    have h1 : (1 : ℝ) < (X.natAbs : ℝ) := lt_of_lt_of_le one_lt_C0 hC0X
    exact_mod_cast h1
  obtain ⟨C₁, hC₁, hboundX⟩ :=
    conditional_n5_triple Z X Y R R' hτ0 hXgt1 hsum hZ hX hY
      hXY hZY hZX hzx hsmall_Z hR2 hC₀ hR'eq hH1XY hmono hC₀X hd1
  exact logH_bound_of_X_lower hτ0 hHgt1 hC₁ hExpH_le_X hboundX

end FourTermABC
