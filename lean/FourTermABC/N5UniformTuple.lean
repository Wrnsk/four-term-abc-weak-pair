module

public import FourTermABC.N5Uniform
public import FourTermABC.N5Tuple
public import FourTermABC.N5WScalar

/-!
  N5UniformTuple.lean

  Constant-parameter pair/tuple wrappers.  The final constant is
  `(Ctriple * C2 C₀) / τ²`, independent of the tuple.
-/

namespace FourTermABC

/-- Constant-parameter pair wrapper. -/
public theorem conditional_n5_pair_const
    (z x₀ : ℤ) (H R R' : ℕ) {τ C₀ Ctriple Ccmp : ℝ}
    (hτ0 : 0 < τ) (hHgt1 : 1 < H)
    (hz : z ≠ 0) (hx₀ : x₀ ≠ 0) (hne : z ≠ x₀)
    (hx₀H : x₀.natAbs = H)
    (hsmall : (z.natAbs : ℝ) ≤
      (H : ℝ) / Real.exp (Wexp τ (H : ℝ)))
    (hsmall_lt : z.natAbs < H)
    (hR2 : 2 ≤ R)
    (hCcmp : 0 < Ccmp)
    (hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ))
    (hH1 : rad (x₀ * (z - x₀)) ≤ R')
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀))
    (hC₀exp : C₀ ≤ Real.exp (Wexp τ (H : ℝ)))
    (hC0exp : C0 ≤ Real.exp (Wexp τ (H : ℝ)))
    (hCtriple : 0 < Ctriple)
    (hboundTriple : ∀ (a b c R' : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) →
      rad ((b * c : ℕ) : ℤ) ≤ R' →
      Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ))) :
    Real.log (H : ℝ) ≤
      Real.exp (((Ctriple * Ccmp) / τ / τ) * F (R : ℝ)) := by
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
  have hlogX : Real.log (X.natAbs : ℝ) ≤
      Real.exp (((Ctriple * Ccmp) / τ) * F (R : ℝ)) :=
    conditional_n5_triple_const Z X Y R R' hτ0 hXgt1 hsum hZ hX hY
      hXY hZY hZX hzx hsmall_Z hR2 hCcmp hFcomp hH1XY hmono hC₀X hd1
      hCtriple hboundTriple
  have hCquad : 0 < (Ctriple * Ccmp) / τ :=
    div_pos (mul_pos hCtriple hCcmp) hτ0
  exact logH_bound_of_X_lower_const hτ0 hHgt1 hCquad hExpH_le_X hlogX

/-- Uniform conditional divided-triple core (the constant is quantified
before the tuple).  The five-term sum/max data are part of the interface
but are not used in the proof. -/
public theorem conditional_n5_tuple_uniform
    (R R' : ℕ) {τ C₀ Ctriple : ℝ}
    (hτ0 : 0 < τ) (hR2 : 2 ≤ R) (hC₀ : 1 ≤ C₀)
    (hFcomp : F (R' : ℝ) ≤ C2 C₀ * F (R : ℝ))
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀))
    (hCtriple : 0 < Ctriple)
    (hboundTriple : ∀ (a b c R' : ℕ),
      0 < a → 0 < b → 0 < c → 1 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      a + b = c →
      (a : ℝ) ≤ (c : ℝ) / Real.exp ((Real.log (c : ℝ)) ^ τ *
        Real.sqrt (logStar 2 (c : ℝ))) →
      rad ((b * c : ℕ) : ℤ) ≤ R' →
      Real.log (c : ℝ) ≤ Real.exp (Ctriple * F (R' : ℝ))) :
    ∃ Cfinal : ℝ, 0 < Cfinal ∧
      ∀ (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H : ℕ),
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        H = maxAbs5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        x₀.natAbs = H →
        1 < H →
        z ≠ 0 → z ≠ x₀ →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        z.natAbs < H →
        (1 : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        C₀ ≤ Real.exp (Wexp τ (H : ℝ)) →
        C0 ≤ Real.exp (Wexp τ (H : ℝ)) →
        rad (x₀ * (z - x₀)) ≤ R' →
        Real.log (H : ℝ) ≤
          Real.exp (((Ctriple * C2 C₀) / τ / τ) * F (R : ℝ)) := by
  let Cfinal : ℝ := (Ctriple * C2 C₀) / τ / τ
  have hCfinal : 0 < Cfinal := by
    dsimp [Cfinal]
    exact div_pos (div_pos (mul_pos hCtriple (C2_pos hC₀)) hτ0) hτ0
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro x₀ x₁ x₂ x₃ x₄ z H hsum hpair hmax hzdef hx₀H hHgt1
    hz hne hsmall hsmall_lt hd1 hC₀exp hC0exp hH1
  exact conditional_n5_pair_const z x₀ H R R' hτ0 hHgt1 hz
    (by
      intro h
      rw [h] at hx₀H
      simp at hx₀H
      omega)
    hne hx₀H hsmall hsmall_lt hR2 (C2_pos hC₀) hFcomp hH1 hmono hC₀exp
    hC0exp hCtriple hboundTriple

/-- Fully uniform conditional divided-triple core: one constant,
chosen before `R` and the tuple, using the uniform triple bound.  The
five-term hypotheses are retained for the wrapper but are not used. -/
public theorem conditional_n5_tuple_uniform_full
    {τ C₀ Ccmp : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ < 1) (_hC₀ : 1 ≤ C₀)
    (hCcmp : 0 < Ccmp)
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀)) :
    ∃ Cfinal : ℝ, 0 < Cfinal ∧
      ∀ (R R' : ℕ), 2 ≤ R → F (R' : ℝ) ≤ Ccmp * F (R : ℝ) →
      ∀ (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H : ℕ),
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        H = maxAbs5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        x₀.natAbs = H →
        1 < H →
        z ≠ 0 → z ≠ x₀ →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        z.natAbs < H →
        (1 : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        C₀ ≤ Real.exp (Wexp τ (H : ℝ)) →
        C0 ≤ Real.exp (Wexp τ (H : ℝ)) →
        rad (x₀ * (z - x₀)) ≤ R' →
        Real.log (H : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) := by
  obtain ⟨Ctriple, hCtriple, hboundTriple⟩ :=
    conditional_triple_bound_uniform hτ0
  refine ⟨(Ctriple * Ccmp) / τ / τ, ?_, ?_⟩
  · exact div_pos (div_pos (mul_pos hCtriple hCcmp) hτ0) hτ0
  · intro R R' hR2 hFcomp x₀ x₁ x₂ x₃ x₄ z H hsum hpair hmax hzdef
      hx₀H hHgt1 hz hne hsmall hsmall_lt hd1 hC₀exp hC0exp hH1
    exact conditional_n5_pair_const z x₀ H R R' hτ0 hHgt1 hz
      (by
        intro h
        rw [h] at hx₀H
        simp at hx₀H
        omega)
      hne hx₀H hsmall hsmall_lt hR2 hCcmp hFcomp hH1 hmono hC₀exp hC0exp
      hCtriple hboundTriple

/-- `|z| ≤ T(H)` and `H > 1` imply `|z| < H`. -/
public lemma small_lt_H_of_small
    {z H : ℕ} {τ : ℝ} (hz : z ≠ 0) (hH : 1 < H)
    (hsmall : (z : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ))) :
    z < H := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hH)
  have hlogpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hWpos : 0 < Wexp τ (H : ℝ) := by
    dsimp [Wexp]
    exact mul_pos (Real.rpow_pos_of_pos hlogpos τ)
      (Real.sqrt_pos.mpr (logStar_pos 2 (H : ℝ)))
  have hexp_gt1 : 1 < Real.exp (Wexp τ (H : ℝ)) := by
    rw [Real.one_lt_exp_iff]
    exact hWpos
  have hdiv_lt : (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) < (H : ℝ) :=
    div_lt_self hHpos hexp_gt1
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hz
  have hlt : (z : ℝ) < (H : ℝ) := lt_of_le_of_lt hsmall hdiv_lt
  exact_mod_cast hlt

/-- Uniform conditional divided-triple core with `R` tied to the
five-term radical.  This is not the paper's full `n=5` reduction: the
`H`-on-pair and `z=0` cases are outside, and the five-term data are
unused. -/
public theorem conditional_n5_tuple_uniform_rad
    {τ C₀ Ccmp : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ < 1) (_hC₀ : 1 ≤ C₀)
    (hCcmp : 0 < Ccmp)
    (hmono : MonotoneOn (Wscale τ) (Set.Ici C₀)) :
    ∃ Cfinal : ℝ, 0 < Cfinal ∧
      ∀ (R R' : ℕ), 2 ≤ R → F (R' : ℝ) ≤ Ccmp * F (R : ℝ) →
      ∀ (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H : ℕ),
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        H = maxAbs5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        R = rad (x₀ * x₁ * x₂ * x₃ * x₄) →
        x₀.natAbs = H →
        1 < H →
        z ≠ 0 → z ≠ x₀ →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        (1 : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        C₀ ≤ Real.exp (Wexp τ (H : ℝ)) →
        C0 ≤ Real.exp (Wexp τ (H : ℝ)) →
        rad (x₀ * (z - x₀)) ≤ R' →
        Real.log (H : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) := by
  obtain ⟨Cfinal, hCfinal, hbound⟩ :=
    conditional_n5_tuple_uniform_full hτ0 _hτ1 _hC₀ hCcmp hmono
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro R R' hR2 hFcomp x₀ x₁ x₂ x₃ x₄ z H hsum hpair hmax hzdef
    hRdef hx₀H hHgt1 hz hne hsmall hd1 hC₀exp hC0exp hH1
  have hzabs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hsmall_lt : z.natAbs < H := small_lt_H_of_small hzabs hHgt1 hsmall
  exact hbound R R' hR2 hFcomp x₀ x₁ x₂ x₃ x₄ z H hsum hpair hmax hzdef
    hx₀H hHgt1 hz hne hsmall hsmall_lt hd1 hC₀exp hC0exp hH1

/-- Uniform divided-triple core taking the paper's inequality
`R' ≤ C₀R²`; the `F` comparison is derived from `F_comparison` and
`F_quadratic_comparison`, and `Wscale` monotonicity is derived from
`WmonoK_spec` under the threshold `WmonoK τ ≤ C₀`.  Scope: `H` off the
small pair, `z≠0`, `0<τ<1`, and the `(W)` case `α=1/2`, `D=1`.  The
five-term sum/max data are unused. -/
public theorem conditional_n5_tuple_uniform_rad_of_le
    {τ C₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hC₀ : 1 ≤ C₀)
    (hKC : WmonoK τ ≤ C₀) :
    ∃ Cfinal : ℝ, 0 < Cfinal ∧
      ∀ (R R' : ℕ), 2 ≤ R → 2 ≤ R' → (R' : ℝ) ≤ C₀ * (R : ℝ) ^ 2 →
      ∀ (x₀ x₁ x₂ x₃ x₄ z : ℤ) (H : ℕ),
        x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
        PairwiseCoprime5 x₀ x₁ x₂ x₃ x₄ →
        H = maxAbs5 x₀ x₁ x₂ x₃ x₄ →
        z = x₀ + x₁ + x₂ →
        R = rad (x₀ * x₁ * x₂ * x₃ * x₄) →
        x₀.natAbs = H →
        1 < H →
        z ≠ 0 → z ≠ x₀ →
        (z.natAbs : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        (1 : ℝ) ≤ (H : ℝ) / Real.exp (Wexp τ (H : ℝ)) →
        C₀ ≤ Real.exp (Wexp τ (H : ℝ)) →
        C0 ≤ Real.exp (Wexp τ (H : ℝ)) →
        rad (x₀ * (z - x₀)) ≤ R' →
        Real.log (H : ℝ) ≤ Real.exp (Cfinal * F (R : ℝ)) := by
  have hspec := WmonoK_spec hτ0 hτ1
  have hmono : MonotoneOn (Wscale τ) (Set.Ici C₀) := by
    intro x hx y hy hxy
    exact hspec.2 (le_trans hKC hx) (le_trans hKC hy) hxy
  let Ccmp : ℝ := C1 * C2 C₀
  have hCcmp : 0 < Ccmp := mul_pos C1_pos (C2_pos hC₀)
  obtain ⟨Cfinal, hCfinal, hbound⟩ :=
    conditional_n5_tuple_uniform_rad hτ0 hτ1 hC₀ hCcmp hmono
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro R R' hR2 hR'2 hR'le x₀ x₁ x₂ x₃ x₄ z H hsum hpair hmax hzdef
    hRdef hx₀H hHgt1 hz hne hsmall hd1 hC₀exp hC0exp hH1
  have hR2real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR'2real : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'2
  have hF1 : F (R' : ℝ) ≤ C1 * F (C₀ * (R : ℝ) ^ 2) :=
    F_comparison hR'2real hR'le
  have hF2 : F (C₀ * (R : ℝ) ^ 2) ≤ C2 C₀ * F (R : ℝ) :=
    F_quadratic_comparison hC₀ hR2real
  have hFcomp : F (R' : ℝ) ≤ Ccmp * F (R : ℝ) := by
    calc
      F (R' : ℝ) ≤ C1 * F (C₀ * (R : ℝ) ^ 2) := hF1
      _ ≤ C1 * (C2 C₀ * F (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hF2 (le_of_lt C1_pos)
      _ = Ccmp * F (R : ℝ) := by ring
  exact hbound R R' hR2 hFcomp x₀ x₁ x₂ x₃ x₄ z H
    hsum hpair hmax hzdef hRdef hx₀H hHgt1 hz hne hsmall hd1 hC₀exp
    hC0exp hH1

end FourTermABC
