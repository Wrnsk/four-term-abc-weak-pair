# Lean formalization

This directory contains Lean 4 + Mathlib formalization of results in
`../notes/`.

## Setup

Install `elan` (the Lean version manager) from
https://leanprover-community.github.io/get_started.html. Then run:

    lake build

The first build downloads Mathlib (~30 minutes, ~5 GB). Subsequent
builds are fast.

## Current contents

- `FourTermABC/Basic.lean` — the coprimality lemma from Step 1 of
  note 04: if `x₁ + x₂ + x₃ + x₄ = 0` and `IsCoprime x₃ x₄`, then
  `IsCoprime (x₁ + x₂) x₃` and `IsCoprime (x₁ + x₂) x₄`.
- `FourTermABC/Reduction.lean` — the **Step-1 reduction** of note 04
  (`FourTermABC.exists_triple`): an admissible quadruple with a small pair
  sum produces `a b c : ℕ` with `0 < a, b, c`, `a + b = c = H`,
  `a = |x₁ + x₂|`, pairwise coprime, and `b * c ∣ product`.  The case split
  `H = |x₁|, |x₂|, |x₃|, |x₄|`, the sign analysis (`y ≠ 0`, opposite signs),
  and the divisibility are all proved; no `sorry`.
- `FourTermABC/Radical.lean` — the squarefree kernel `rad` (via Mathlib's
  `UniqueFactorizationMonoid.radical`) and the strengthened Step-1 theorem
  `FourTermABC.exists_triple_rad`, which additionally gives
  `rad (b * c) ∣ rad (x₁ x₂ x₃ x₄)` — the note's `R' | R`.
- `FourTermABC/LogStar.lean` — the truncated iterated logarithm
  `logStar k t = max (log_k t, 1)` (with the paper's truncation convention),
  plus basic lemmas: `1 ≤ logStar`, positivity, unfolding for
  `k = 0,1,2,3`, and `logStar (k+1) t = Real.log (logStar k t)` when the
  relevant iterates are `≥ 1`.  Caveat: Mathlib's `Real.log` is `log |x|`,
  not a junk value; the definition matches the paper for `t ≥ 2` and
  `k ≤ 3` (all uses in this project).
- `FourTermABC/Theorem22.lean` — **Theorem 2.2 of Pasten–Sepúlveda-Manso,
  taken as an axiom** (`FourTermABC.theorem_2_2`), with the exact statement
  `log(c/a)/log_2^*(c) ≤ exp(κ · (log_3^* rad(bc)/log_2^* rad(bc)) ·
  log rad(bc))`.  This is the only unproved **axiom** of the four-term
  development; the `n = 5` interfaces have additional explicit analytic
  hypotheses (see `notes/22_lean_n5_plan.md`).
- `FourTermABC/Analytic.lean` — the easy part of the analytic chain:
  from the weakened-pair hypothesis `(W)` plus Theorem 2.2, derive
  `(log c)^τ · sqrt(log_2^* c) / log_2^* c ≤ exp(κ F(R'))` and its
  logarithmic form `τ log log c − (1/2) log log_2^* c ≤ κ F(R')`.
  It also contains the `κ`-parameterized variants
  `step3_combined_with_kappa`, `step4_log_of_step3`, and
  `step4_log_with_kappa`, used to keep `κ` fixed across quadruples, and
  the `D`-versions `step3_div_D`, `step4_log_of_step3_D` for note 14.
- `FourTermABC/Absorption.lean` — the absorption step:
  `logStar 3 c / log log c → 0`, and consequently for every `τ > 0`
  there is `C` with `log_3^*(c) ≤ τ · log log c` for all `c ≥ C`.
- `FourTermABC/Step5.lean` — the monotonicity part of Step 5:
  `C0 = exp(exp(exp 1))`, `F u = (log_3^* u / log_2^* u) · log u`,
  `F u = g(log u)` on `[C0, ∞)`, and `F` is strictly increasing on
  `[C0, ∞)` (via `g'(t) = (log log t · (log t − 1) + 1)/(log t)^2 > 0`).
- `FourTermABC/Comparison.lean` — the comparison `F(R') ≤ C1 · F(R)` for
  `2 ≤ R' ≤ R`, with explicit constants instead of compactness:
  `F(u) ≥ log 2` for `u ≥ 2`, `F(u) ≤ exp(exp 1)` for `2 ≤ u ≤ C0`,
  and `C1 = exp(exp 1) / log 2`.
- `FourTermABC/QuadraticComparison.lean` — the **quadratic**
  comparison `F(C R²) ≤ C₂(C) F(R)` for `C ≥ 1`, `R ≥ 2`, with an
  explicit (deliberately crude) constant
  `C₂(C) = 100 + log(max(C³, C·C0²))/log 2`.  The proof uses
  `F u ≤ log u` and the elementary bound `g(3t) ≤ 100 g(t)` for
  `t ≥ e^e`; no compactness/asymptotic argument is needed.  This is a
  formalized, weaker-constant version of note 39.
  `conditional_n5_log_compare` accepts an arbitrary comparison
  `F R' ≤ c1 F R`, so the conditional interface already supports
  `H1_2` with this constant.
- `FourTermABC/Assembly.lean` — helper lemmas for the final assembly:
  `0 < rad z`, `2 ≤ rad (m : ℤ)` when `2 ≤ m`, and
  `log (log_2^* c) = log_3^* c` on `c ≥ C0`.
- `FourTermABC/Main.lean` — the final theorem `main_bound`, which is
  exactly `(★)`: for a quadruple satisfying `(W)`, there is `C > 0` with
  `log H ≤ exp(C F(rad(x₁x₂x₃x₄)))`.
- `FourTermABC/Corollary2.lean` — Corollary 2:
  `(∀ ε > 0, ∃ K > 0, log H ≤ K · rad(x₁x₂x₃x₄)^ε)`, derived from
  `(★)` using `log_3^* R / log_2^* R → 0`.
- `FourTermABC/Uniform.lean` — the uniform forms
  `main_bound_uniform` (`∃ C, ∀ quadruples, ...`) and
  `corollary2_uniform` (`∀ ε > 0, ∃ K, ∀ quadruples, ...`), matching the
  quantifier order of note 04.
- `FourTermABC/Budget.lean` — the budget step of note 14:
  `step4_log_budget`, which turns a `D` factor consuming at most `τ - η`
  of the `τ log log c` budget into `(η/2) log log c ≤ κ F(R')`.
- `FourTermABC/UniformD.lean` — the full `D`-general theorem of note 14:
  `main_bound_uniform_D` and `corollary2_uniform_D`, under
  `log D(u) ≤ (τ - η) log log u` on `u ≥ C0`.
- `FourTermABC/UniformAlpha.lean` — the `α`-general theorem
  (`α ∈ [0,1]`): `main_bound_uniform_alpha` and
  `corollary2_uniform_alpha`.
- `FourTermABC/UniformAlphaD.lean` — the combined `(α, D)` theorem of
  note 15: `main_bound_uniform_alpha_D` and
  `corollary2_uniform_alpha_D`.
- `FourTermABC/ConditionalTripleAlphaAll.lean` — the uniform conditional
  triple bound for general `α`, `D=1`.
- `FourTermABC/ConditionalTripleAlphaD.lean` — the uniform conditional
  triple bound for general `α` and a budgeted `D`.
- `FourTermABC/ConditionalSingleton.lean` — a related abstract
  `(W)`-transfer, **not** note 20's power-saving lemma:
  `conditional_triple_bound` (from `rad (b*c) ≤ R`) and
  `conditional_triple_bound_rad` (from `rad (a*b*c) ≤ R`); both conclude
  `log c ≤ exp(C F R)` for a pairwise coprime triple `a+b=c` satisfying
  `(W)`.
- `FourTermABC/ConditionalN5.lean` — the `n = 5` interfaces:
  `conditional_n5_of_abc` (simplified, with `H ≤ c`),
  `conditional_n5_log` (the full log return: from `H ≤ c * d`,
  `d ≤ H^{1-η}`, `(W)` and `rad(a*b*c) ≤ R`, conclude
  `log H ≤ exp(C' F R)`), and `conditional_n5_log_compare` (the same
  with an explicit comparison hypothesis `F R' ≤ c1 * F R` for an
  arbitrary `c1 > 0`, and `rad(a*b*c) ≤ R'`).
- `FourTermABC/ConditionalN5Quadratic.lean` — the H1_2 wrapper
  `conditional_n5_log_quadratic`: it takes `R' = C R²`, obtains
  `F R' ≤ C₂(C) F R` from `F_quadratic_comparison`, and calls
  `conditional_n5_log_compare`.  It does **not** prove H1_2.
- `FourTermABC/N5Basic.lean` — definitions for the `n = 5` case:
  `PairwiseCoprime5`, `maxAbs5`, `maxAbs5_eq`, `natAbs_le_maxAbs5`.
- `FourTermABC/N5Triple.lean` — the zero-sum triple lemma
  (`natAbs_eq_add_of_add_eq_zero`, `exists_abc_of_add_eq_zero`), the
  division by `gcd` with pairwise coprimality
  (`exists_coprime_triple`), and the radical divisibility
  (`rad_abc_dvd_of_coprime_triple`, `exists_abc_rad_dvd`,
  `exists_abc_rad_dvd_coprime`, the last also with
  `c = max (max |Z| |X|) |Y|`).  The remaining analytic inputs are
  listed in `notes/22_lean_n5_plan.md` (Stage 5b).
- `FourTermABC/N5HOff.lean` — the H-off divided-triple reduction:
  `HOffData`, `ofTerms` (constructs `d=gcd(a,s)` and the divided
  triple), `ofTuple` (labels `a=x₀`, `b=x₁+x₂`, `s=x₃+x₄` and derives
  `b<0`, `|b|≤2H`, `|s|≤|b|`), pairwise coprimality, the PSM triple
  `(psmA,psmB,psmC)`, direct application of `theorem_2_2`
  (`psm_bound'`), absorption and power-form absorption
  (`absorption_R`, `hoff_final_alphaD`), and the H1_2-type quadratic
  interface (`absorption_R_quadratic`, `hoff_final_alphaD_quadratic`).
  It does **not** prove H1_2, the smallness input, or the `D`/`logStar`
  thresholds.

## Status

The project compiles: `lake build` succeeds (6743 jobs) with Lean
4.37.0-rc1 and the Mathlib revision pinned in `lake-manifest.json`.

The reduction, the `R' | R` interface, `log_k^*`, the Theorem 2.2 axiom,
Steps 3–4 (logarithmic form), the absorption step, the monotonicity of
`F`, the comparisons `F(R') ≤ C1 F(R)` and
`F(C R²) ≤ C₂(C) F(R)`, the auxiliary assembly lemmas, the
final theorem `(★)`, Corollary 2 (`log H ≪_ε rad^ε`), and the **uniform**
forms of both are formalized.  The analytic `D`-chain of note 14
(`step3_div_D`, `step4_log_of_step3_D`, `step4_log_budget`) and the full
`D`-general `main_bound_uniform_D` / `corollary2_uniform_D`, and the
`α`-general `main_bound_uniform_alpha` / `corollary2_uniform_alpha`, and
the combined `(α, D)` `main_bound_uniform_alpha_D` /
`corollary2_uniform_alpha_D` are also formalized.  A related abstract
`(W)`-transfer is formalized in `ConditionalSingleton.lean`
(`conditional_triple_bound`, `conditional_triple_bound_rad`); it is not
note 20's power-saving lemma.  The `n = 5` interfaces
(`ConditionalN5.lean`) make the `(W)` transfer, the comparison
`F R' ≤ c1 * F R`, and the link `H ≤ c*d`, `d ≤ H^{1-η}` explicit
hypotheses.

**Correction for the weak pair condition.**  The `d ≤ H^{1-η}` input
in `ConditionalN5.lean` is *not* implied by the weak pair condition
`d ≤ T(H)`; in fact `T(H) ≫ H^{1-η}` for `τ < 1`.  The correct
Step-5 return for `T(H)` is `ConditionalN5T.conditional_n5_log_T`:
from `H ≤ c*d` and `d ≤ H/exp(Wexp τ H)` it derives
`Wexp τ H ≤ log c`, hence `log H ≤ exp((C/τ)F R)`.

`N5Assembly.conditional_n5_triple` now assembles the divided triple:
from `-Z + X + Y = 0`, pairwise coprimality, `Z.natAbs < X.natAbs`,
the weak pair condition on `Z`, H1_2 in the form
`rad(Z*X*Y) ≤ R' = C₀R²`, and `MonotoneOn (Wscale τ)`, it derives
`log X.natAbs ≤ exp(C F R)`.  The remaining smallness input
`1 ≤ X.natAbs / exp(Wexp τ X.natAbs)` is the statement `T(X.natAbs) ≥ 1`
(for large `X`).

`N5Five.conditional_n5_pair` is the small-pair wrapper: it divides by
`g = gcd(z,x₀)`, uses `small_after_division`,
`exp_Wexp_le_of_g_small`, and `logH_bound_of_X_lower` to derive
`log H ≤ exp(C F R)` from the pair data.  The five-term tuple only
enters through `z = x₀+x₁+x₂`.

`N5Tuple.conditional_n5_tuple_per_instance` is the final five-term wrapper:
`H = maxAbs5`, `z = x₀+x₁+x₂`, and it calls
`conditional_n5_pair`.

**Audit caveat (note 51).**  The uniform form is
`N5UniformTuple.conditional_n5_tuple_uniform_rad_of_le`: it takes the
paper's inequality `R' ≤ C₀R²`; the `F` comparison is derived from
`F_comparison` and `F_quadratic_comparison`.  The constant is
quantified before `R`, `R'`, and the tuple.  It assumes
`0 < τ < 1`.  The radical hypothesis is the two-factor
`rad(x₀·(z-x₀))` (the earlier three-factor form was repaired).
`conditional_n5_tuple_uniform_rad` additionally ties `R` to the
five-term radical.  Remaining statement gaps: the five-term
hypotheses are unused (the core is a divided-triple theorem), and only
the `H`-off-pair, `z≠0` case is covered.  The Lean covers
`α=1/2, D=1`, not general `α,D`.  The proof term is sound (no
`sorry`, only `theorem_2_2`); details in
`../notes/51_lean_audit_findings.md`.

The `H`-on-pair orientation is
`N5HOnPair.conditional_n5_h_on_pair_tuple` (five-term wrapper) with
reduced core `conditional_n5_h_on_pair`; it needs no H1_2.  The
wrapper derives `z+x₃+x₄=0` from the tuple sum, extracts the pairwise
coprimality data, and reduces to the core.  The pair ordering
`|x₄|≤|x₃|` is an input; the equality `|z|+|x₄|=|x₃|` is derived by
`natAbs_add_eq_of_sum_zero`.

The `z=0` orientation is `N5ZeroPair.conditional_n5_zero_pair`: it
applies the uniform triple bound to `(1,H,H+1)` and takes the H1_0_2
inequality `rad(H(H+1))≤C0R²`; the `F` comparison is derived from
`F_comparison`.

The first two arithmetic inputs are now formalized:
`N5Triple.exists_abc_rad_dvd_coprime_H_le` gives `H ≤ c*d` and
`d ≤ |z|` for the divided triple, and `N5Triple.exists_abc_small_Z`
returns the small term `a = Z.natAbs` when `Z` is smaller than `X`.
`N5W.power_saving_of_small_z` derives `a ≤ c^{1-η}` from
`a*g ≤ z`, `H ≤ c*g`, `z ≤ H^{1-η}`, and `N5W.W_of_power_saving`
converts that power saving into the `(W)` hypothesis once
`sqrt(log_2^* c) ≤ η (log c)^{1-τ}`.

The analytic threshold `exists_logStar_two_sqrt_threshold` is now
formalized with an explicit constant.  However, the power-saving route
is **stronger** than the project's weak pair condition: for `τ < 1`,
`T(H)=H/exp((log H)^τ sqrt(logStar H))` is much larger than
`H^{1-η}`, so `|z| ≤ T(H)` does **not** imply `|z| ≤ H^{1-η}`.

The direct `(W)` transfer is reduced to the monotonicity of
`Wscale τ u = u/exp(Wexp τ u)`:
`W_of_small_pair_of_monotone` handles the correct `g > 1` case.  It
uses `H ≤ c*g` (hence `H/g ≤ c`), the monotonicity of `Wscale τ`, and
`Wexp τ (H/g) ≤ Wexp τ H` (from `Wexp_monotoneOn` in `N5WDeriv`) to
derive `a ≤ Wscale τ c`, which is exactly `(W)`.  The remaining analytic goal
is `MonotoneOn (Wscale τ) (Ici C)` for large `C`; this is plausible
because `u * d/du (Wexp τ u) → 0` for `τ < 1`.
`Wscale_monotone_of_deriv_pos` reduces it to continuity and
`0 < deriv (Wscale τ) u` on `(C,∞)`.
`Wscale_monotoneOn_of_u_mul_deriv_le` further reduces it to the single
scalar bound `u * WexpDeriv τ u ≤ 1/2` on `(K,∞)`.
`N5WDeriv.lean` computes `WexpDeriv = d/du Wexp` and proves
`hasDerivAt_Wscale`:
`deriv (Wscale τ) u = exp(-Wexp τ u) * (1 - u * WexpDeriv τ u)`.
It also proves the simplification
`u * WexpDeriv τ u = (log u)^(τ-1) *
(τ sqrt(log log u) + 1/(2 sqrt(log log u)))`.

**W monotonicity (formalized 2026-12-07).**  `N5WScalar` proves
`u * WexpDeriv τ u → 0` via `isLittleO_log_rpow_atTop`, hence
eventually `u * WexpDeriv τ u ≤ 1/2`, hence
`exists_Wscale_monotoneOn : ∃ K, C0 < K ∧ MonotoneOn (Wscale τ) (Ici K)`.
The final `_of_le` theorem uses the explicit threshold
`WmonoK τ ≤ C₀` instead of assuming `MonotoneOn` at `C₀`.  The only
unproved **axiom** is `theorem_2_2`; there is no `sorry`.

The project uses Lean's `module` system: declarations are private by
default, and the public API is marked `public` (with `public import`), so
downstream files can use the lemmas.

See [`../notes/13_lean_formalization_summary.md`](../notes/13_lean_formalization_summary.md)
for a module map and the exact statements, and
[`../notes/16_theorem_2_2_feasibility.md`](../notes/16_theorem_2_2_feasibility.md)
for what closing the last axiom (Theorem 2.2) would require.

## Roadmap

- [x] Coprimality lemma from note 04, Step 1.
- [x] Step-1 reduction (combinatorial): `FourTermABC/Reduction.lean`;
      plan in `../notes/10_lean_reduction_plan.md`.
- [x] Definition of `rad` and the `R' | R` interface:
      `FourTermABC/Radical.lean`.
- [x] Definition of `log_k^*` and basic truncation lemmas:
      `FourTermABC/LogStar.lean`.
- [x] Theorem 2.2 of Pasten–Sepúlveda-Manso as a clearly marked axiom:
      `FourTermABC/Theorem22.lean`.
- [x] Steps 3–4 (logarithmic form):
      `FourTermABC/Analytic.lean` (`step3_combined`, `step4_log`).
- [x] Absorption of `log_3^* c = o(log log c)`:
      `FourTermABC/Absorption.lean`.
- [x] Monotonicity of `F` (Step 5): `FourTermABC/Step5.lean`.
- [x] Comparison `F(R') ≤ C1 F(R)` with explicit constants:
      `FourTermABC/Comparison.lean`.
- [x] Auxiliary assembly lemmas: `FourTermABC/Assembly.lean`.
- [x] Final theorem `(★)`: `FourTermABC/Main.lean` (`main_bound`).
- [x] Corollary 2 (`log H ≪_ε rad^ε`):
      `FourTermABC/Corollary2.lean` (`corollary2`).
- [x] Uniform forms: `FourTermABC/Uniform.lean`
      (`main_bound_uniform`, `corollary2_uniform`).
- [x] `H ≤ c*d` and `d ≤ |z|` for the divided `n=5` triple:
      `FourTermABC/N5Triple.lean`
      (`exists_abc_rad_dvd_coprime_H_le`, `exists_abc_small_Z`).
- [x] Power saving `a ≤ c^{1-η}` from `z ≤ H^{1-η}`:
      `FourTermABC/N5W.lean` (`power_saving_of_small_z`).
- [x] Power saving implies `(W)` under the explicit threshold:
      `FourTermABC/N5W.lean` (`W_of_power_saving`).
- [x] Analytic threshold `sqrt(log_2^* c) ≤ η (log c)^{1-τ}` for
      large `c`: `FourTermABC/N5W.lean`
      (`exists_logStar_two_sqrt_threshold`).
- [x] Direct `(W)` reduction from `|z| ≤ T(H)` to monotonicity of
      `Wscale τ`: `FourTermABC/N5W.lean`
      (`W_of_small_pair_of_monotone`).
- [x] Derivative `WexpDeriv` and `hasDerivAt_Wscale`:
      `FourTermABC/N5WDeriv.lean`.
- [x] Scalar bound `u * WexpDeriv τ u < 1` for large `u`:
      `FourTermABC/N5WScalar.lean`.
- [x] Eventual monotonicity `MonotoneOn (Wscale τ) (Ici C)`:
      `FourTermABC/N5WScalar.lean`.
- [x] Correct weak-pair return `d ≤ T(H)`:
      `FourTermABC/ConditionalN5T.lean` (`conditional_n5_log_T`).
- [x] Divided-triple assembly with H1_2 and `Wscale` monotonicity:
      `FourTermABC/N5Assembly.lean` (`conditional_n5_triple`).
- [x] Small-pair wrapper (division by `g = gcd(z,x₀)`):
      `FourTermABC/N5Five.lean` (`conditional_n5_pair`).
- [x] Five-term tuple wrapper: `FourTermABC/N5Tuple.lean`
      (`conditional_n5_tuple_per_instance`).
