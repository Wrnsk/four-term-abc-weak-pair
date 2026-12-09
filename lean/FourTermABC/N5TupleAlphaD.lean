module

public import FourTermABC.N5Tuple
public import FourTermABC.N5UniformAlphaD

/-!
  N5TupleAlphaD.lean

  Pair-level consumer of the α,D triple assembly.
-/

namespace FourTermABC

/-- Pair wrapper for the `(α,D)` scale. -/
public theorem conditional_n5_pair_const_alpha_D
    (z x₀ : ℤ) (H R R' : ℕ) {τ α η C₀ Ctriple Ccmp : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hητ : η < τ)
    (hHgt1 : 1 < H)
    (hz : z ≠ 0) (hx₀ : x₀ ≠ 0) (hne : z ≠ x₀)
    (hx₀H : x₀.natAbs = H)
    (hsmall : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (EalphaD τ α D (H : ℝ)))
    (hsmall_lt : z.natAbs < H)
    (hR2 : 2 ≤ R)
    (hCcmp : 0 < Ccmp)
    (hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ))
    (hH1 : rad (x₀ * (z - x₀)) ≤ R')
    (hmono : MonotoneOn (GalphaD τ α D) (Set.Ici C₀))
    (hEmono : MonotoneOn (EalphaD τ α D) (Set.Ici C₀))
    (hC₀exp : C₀ ≤ Real.exp (EalphaD τ α D (H : ℝ)))
    (hC0exp : C0 ≤ Real.exp (EalphaD τ α D (H : ℝ)))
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
    (hDpos : ∀ u, C0 ≤ u → 0 < D u)
    (hbudget : ∀ u, C0 ≤ u →
      Real.log (D u) ≤ (τ - η) * Real.log (Real.log u))
    (hLposH : 0 < Real.log (H : ℝ))
    (hS1H : 1 ≤ Real.log (Real.log (H : ℝ))) :
    Real.log (H : ℝ) ≤
      Real.exp ((((Ctriple * Ccmp) / η) / η) * F (R : ℝ)) := by
  obtain ⟨Z, X, Y, hZ, hX, hY, hsum, hZX, hZY, hXY,
    g, hg, hz_eq, hx_eq, hzx_eq⟩ :=
    exists_coprime_triple z x₀ hz hx₀ hne
  have hgle : g ≤ z.natAbs := by
    rw [hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left g (Int.natAbs_pos.mpr hZ)
  have hgsmall : (g : ℝ) ≤
      (H : ℝ) / Real.exp (EalphaD τ α D (H : ℝ)) :=
    le_trans (by exact_mod_cast hgle) hsmall
  have hXg : X.natAbs * g = H := by
    rw [← hx₀H, hx_eq, Int.natAbs_mul, Int.natAbs_natCast]
  have hXleH : X.natAbs ≤ H := by
    rw [← hXg]
    exact Nat.le_mul_of_pos_right X.natAbs hg
  have hExpH_le_X : Real.exp (EalphaD τ α D (H : ℝ)) ≤ (X.natAbs : ℝ) :=
    exp_E_le_of_g_small hg hXg hgsmall
  have hC₀X : C₀ ≤ (X.natAbs : ℝ) := le_trans hC₀exp hExpH_le_X
  have hC0X : C0 ≤ (X.natAbs : ℝ) := le_trans hC0exp hExpH_le_X
  have hC₀H : C₀ ≤ (H : ℝ) :=
    le_trans hC₀X (by exact_mod_cast hXleH)
  have hC0H : C0 ≤ (H : ℝ) :=
    le_trans hC0X (by exact_mod_cast hXleH)
  have hXleH' : (X.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast hXleH
  have hE : EalphaD τ α D (X.natAbs : ℝ) ≤ EalphaD τ α D (H : ℝ) :=
    hEmono hC₀X hC₀H hXleH'
  have hsmall_Z : (Z.natAbs : ℝ) ≤
      (X.natAbs : ℝ) / Real.exp (EalphaD τ α D (X.natAbs : ℝ)) := by
    have hsmall' : (z.natAbs : ℝ) ≤
        (x₀.natAbs : ℝ) / Real.exp (EalphaD τ α D (x₀.natAbs : ℝ)) := by
      simpa [hx₀H] using hsmall
    have hE' : EalphaD τ α D (X.natAbs : ℝ) ≤
        EalphaD τ α D (x₀.natAbs : ℝ) := by
      simpa [hx₀H] using hE
    exact small_after_division_E hg hz_eq hx_eq hsmall' hE'
  have hzx : Z.natAbs < X.natAbs := by
    have h : Z.natAbs * g < X.natAbs * g := by
      calc
        Z.natAbs * g = z.natAbs := by
          rw [hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
        _ < H := hsmall_lt
        _ = X.natAbs * g := hXg.symm
    exact (Nat.mul_lt_mul_right hg).mp h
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
  have hlogX_ge : EalphaD τ α D (H : ℝ) ≤ Real.log (X.natAbs : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hExpH_le_X
    simpa [Real.log_exp] using h
  have hWX_le_logX : EalphaD τ α D (X.natAbs : ℝ) ≤ Real.log (X.natAbs : ℝ) :=
    le_trans hE hlogX_ge
  have hXpos : (0 : ℝ) < (X.natAbs : ℝ) := by positivity
  have hexpX_le : Real.exp (EalphaD τ α D (X.natAbs : ℝ)) ≤ (X.natAbs : ℝ) := by
    calc
      Real.exp (EalphaD τ α D (X.natAbs : ℝ)) ≤
          Real.exp (Real.log (X.natAbs : ℝ)) := Real.exp_le_exp.mpr hWX_le_logX
      _ = (X.natAbs : ℝ) := Real.exp_log hXpos
  have hd1 : (1 : ℝ) ≤ (X.natAbs : ℝ) /
      Real.exp (EalphaD τ α D (X.natAbs : ℝ)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    simpa using hexpX_le
  have hXgt1 : 1 < X.natAbs := by
    have h1 : (1 : ℝ) < (X.natAbs : ℝ) := lt_of_lt_of_le one_lt_C0 hC0X
    exact_mod_cast h1
  have hLposX : 0 < Real.log (X.natAbs : ℝ) := Real.log_pos (by exact_mod_cast hXgt1)
  have hS1X : 1 ≤ Real.log (Real.log (X.natAbs : ℝ)) := by
    have h := one_le_logStar 2 (X.natAbs : ℝ)
    rwa [logStar_two_eq_log_log_of_C0_le hC0X] at h
  have hDposX : 0 < D (X.natAbs : ℝ) := hDpos _ hC0X
  have hbudgetX : Real.log (D (X.natAbs : ℝ)) ≤
      (τ - η) * Real.log (Real.log (X.natAbs : ℝ)) := hbudget _ hC0X
  have hlogX : Real.log (X.natAbs : ℝ) ≤
      Real.exp (((Ctriple * Ccmp) / η) * F (R : ℝ)) :=
    conditional_n5_triple_const_alpha_D Z X Y R R'
      hτ0 hα0 hα1 hη0 hητ hXgt1 hsum hZ hX hY hXY hZY hZX hzx
      hsmall_Z hR2 hCcmp hFcomp hH1XY hmono hC₀X hC0X hd1 hCtriple
      hboundTriple hDposX hbudgetX hLposX hS1X
  have hDposH : 0 < D (H : ℝ) := hDpos _ hC0H
  have hbudgetH : Real.log (D (H : ℝ)) ≤
      (τ - η) * Real.log (Real.log (H : ℝ)) := hbudget _ hC0H
  exact logH_bound_of_EalphaD_lower
    (H := H) (X := X.natAbs) (R := R) (D := D)
    (τ := τ) (α := α) (η := η) (C := (Ctriple * Ccmp) / η)
    hη0 hα0 hLposH hS1H hDposH
    (by
      calc
        D (H : ℝ) = Real.exp (Real.log (D (H : ℝ))) :=
          (Real.exp_log hDposH).symm
        _ ≤ Real.exp ((τ - η) * Real.log (Real.log (H : ℝ))) :=
          Real.exp_le_exp.mpr hbudgetH
        _ = (Real.log (H : ℝ)) ^ (τ - η) := by
          rw [Real.rpow_def_of_pos hLposH (τ - η)]
          congr 1
          ring)
    hExpH_le_X hlogX

/-- Tuple wrapper for the `(α,D)` scale. -/
public theorem conditional_n5_tuple_alpha_D
    (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H R R' : ℕ)
    {τ α η C₀ Ctriple Ccmp : ℝ} {D : ℝ → ℝ}
    (hτ0 : 0 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hητ : η < τ)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 0)
    (hpair : PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄)
    (hmax : H = maxAbs5 x₀ x₁ x₂ x₃ x₄)
    (hzdef : z = x₀ + x₁ + x₂)
    (hx₀H : x₀.natAbs = H) (hHgt1 : 1 < H)
    (hz : z ≠ 0) (hne : z ≠ x₀)
    (hsmall : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (EalphaD τ α D (H : ℝ)))
    (hR2 : 2 ≤ R) (hCcmp : 0 < Ccmp)
    (hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ))
    (hH1 : rad (x₀ * (z - x₀)) ≤ R')
    (hmono : MonotoneOn (GalphaD τ α D) (Set.Ici C₀))
    (hEmono : MonotoneOn (EalphaD τ α D) (Set.Ici C₀))
    (hC₀exp : C₀ ≤ Real.exp (EalphaD τ α D (H : ℝ)))
    (hC0exp : C0 ≤ Real.exp (EalphaD τ α D (H : ℝ)))
    (hC0H : C0 ≤ (H : ℝ))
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
    (hDpos : ∀ u, C0 ≤ u → 0 < D u)
    (hbudget : ∀ u, C0 ≤ u →
      Real.log (D u) ≤ (τ - η) * Real.log (Real.log u)) :
    Real.log (H : ℝ) ≤
      Real.exp ((((Ctriple * Ccmp) / η) / η) * F (R : ℝ)) := by
  have hx₀ : x₀ ≠ 0 := by
    intro h
    rw [h] at hx₀H
    simp at hx₀H
    omega
  have hsmall_lt : z.natAbs < H := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hHgt1)
    have hEpos : 0 < EalphaD τ α D (H : ℝ) := by
      unfold EalphaD
      have hlog : 1 < Real.log (H : ℝ) := one_lt_log_of_C0_le hC0H
      have hS : 0 < Real.log (Real.log (H : ℝ)) := Real.log_pos hlog
      have hD : 0 < D (H : ℝ) := hDpos _ hC0H
      positivity
    have hexp_gt1 : 1 < Real.exp (EalphaD τ α D (H : ℝ)) := by
      rw [Real.one_lt_exp_iff]
      exact hEpos
    have hdiv_lt : (H : ℝ) / Real.exp (EalphaD τ α D (H : ℝ)) < (H : ℝ) :=
      div_lt_self hHpos hexp_gt1
    have hzpos : (0 : ℝ) < (z.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hz
    have hlt : (z.natAbs : ℝ) < (H : ℝ) := lt_of_le_of_lt hsmall hdiv_lt
    exact_mod_cast hlt
  have hLposH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hHgt1)
  have hS1H : 1 ≤ Real.log (Real.log (H : ℝ)) := by
    have h := one_le_logStar 2 (H : ℝ)
    rwa [logStar_two_eq_log_log_of_C0_le hC0H] at h
  exact conditional_n5_pair_const_alpha_D z x₀ H R R'
    hτ0 hα0 hα1 hη0 hητ hHgt1 hz hx₀ hne hx₀H hsmall hsmall_lt
    hR2 hCcmp hFcomp hH1 hmono hEmono hC₀exp hC0exp hCtriple hboundTriple
    hDpos hbudget hLposH hS1H

/-- Final uniform alpha,D statement: thresholds are chosen from the
G/E monotonicity theorems, and the triple constant from the uniform
alpha,D triple bound. -/
public theorem conditional_n5_final_alpha_D
    {τ α η C_D : ℝ} {D : ℝ → ℝ}
    (hD : WDSlow τ α C_D D) (hη0 : 0 < η) (hητ : η < τ)
    (hDpos : ∀ u, C0 ≤ u → 0 < D u)
    (hbudget : ∀ u, C0 ≤ u →
      Real.log (D u) ≤ (τ - η) * Real.log (Real.log u)) :
    ∃ C₀ Cfinal : ℝ, 1 ≤ C₀ ∧ 0 < Cfinal ∧
      ∀ (R R' : ℕ) (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H : ℕ),
        2 ≤ R → 2 ≤ R' → (R' : ℝ) ≤ C₀ * (R : ℝ) ^ 2 →
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        H = maxAbs5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        x₀.natAbs = H → 1 < H →
        z ≠ 0 → z ≠ x₀ →
        (z.natAbs : ℝ) ≤
          (H : ℝ) / Real.exp (EalphaD τ α D (H : ℝ)) →
        C₀ ≤ Real.exp (EalphaD τ α D (H : ℝ)) →
        C0 ≤ Real.exp (EalphaD τ α D (H : ℝ)) →
        C0 ≤ (H : ℝ) →
        rad (x₀ * (z - x₀)) ≤ R' →
        Real.log (H : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) := by
  obtain ⟨Ctriple, hCtriple, hboundTriple⟩ :=
    conditional_triple_bound_uniform_alpha_D
      (τ := τ) (α := α) (η := η) (D := D)
      hD.hτ0 hD.hα0 hD.hα1 hη0 hητ hDpos hbudget
  let C₀ : ℝ := max (GmonoK τ α C_D D hD)
    (max (EmonoK τ α C_D D hD) 1)
  have hC₀G : GmonoK τ α C_D D hD ≤ C₀ := le_max_left _ _
  have hC₀E : EmonoK τ α C_D D hD ≤ C₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀1 : 1 ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hGs := GmonoK_spec hD
  have hEs := EmonoK_spec hD
  have hmono : MonotoneOn (GalphaD τ α D) (Set.Ici C₀) := by
    intro x hx y hy hxy
    exact hGs.2 (le_trans hC₀G hx) (le_trans hC₀G hy) hxy
  have hEmono : MonotoneOn (EalphaD τ α D) (Set.Ici C₀) := by
    intro x hx y hy hxy
    exact hEs.2 (le_trans hC₀E hx) (le_trans hC₀E hy) hxy
  let Ccmp : ℝ := C1 * C2 C₀
  have hCcmp : 0 < Ccmp := mul_pos C1_pos (C2_pos hC₀1)
  let Cfinal : ℝ := ((Ctriple * Ccmp) / η) / η
  have hCfinal : 0 < Cfinal :=
    div_pos (div_pos (mul_pos hCtriple hCcmp) hη0) hη0
  refine ⟨C₀, Cfinal, hC₀1, hCfinal, ?_⟩
  intro R R' x₀ x₁ x₂ x₃ x₄ z H hR2 hR'2 hR'le hsum hpair hmax hzdef
    hx₀H hHgt1 hz hne hsmall hC₀exp hC0exp hC0H hH1
  have hR2real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2real : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'2
  have hF1 : F (R' : ℝ) ≤ C1 * F (C₀ * (R : ℝ) ^ 2) :=
    F_comparison hR'2real hR'le
  have hF2 : F (C₀ * (R : ℝ) ^ 2) ≤ C2 C₀ * F (R : ℝ) :=
    F_quadratic_comparison hC₀1 hR2real
  have hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ) := by
    calc
      F (R' : ℝ) ≤ C1 * F (C₀ * (R : ℝ) ^ 2) := hF1
      _ ≤ C1 * (C2 C₀ * F (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hF2 (le_of_lt C1_pos)
      _ = Ccmp * F (R : ℝ) := by ring
  exact conditional_n5_tuple_alpha_D x₀ x₁ x₂ x₃ x₄ z H R R'
    hD.hτ0 hD.hα0 hD.hα1 hη0 hητ hsum hpair hmax hzdef hx₀H hHgt1
    hz hne hsmall hR2 hCcmp hFcomp hH1 hmono hEmono hC₀exp hC0exp hC0H
    hCtriple hboundTriple hDpos hbudget

end FourTermABC
