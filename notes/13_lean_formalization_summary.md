# Lean formalization: summary and exact statements

This note is a map of the Lean development in `lean/`.  It records what is
formalized, what is assumed, and where the formal statement is weaker than
the pen-and-paper statement of note 04.

## Build

```
cd lean
lake build
```

Lean 4.37.0-rc1, Mathlib pinned in `lake-manifest.json`.  At the time of
writing: **6743 jobs**, no `sorry`, no `admit` (fresh build).

## Module map

| File | Contents |
|---|---|
| `FourTermABC/Basic.lean` | coprimality helper lemmas |
| `FourTermABC/Reduction.lean` | `maxAbs4`, `PairwiseCoprime4`, the Step-1 reduction `exists_triple` |
| `FourTermABC/Radical.lean` | `rad : ℤ → ℕ`, `rad_dvd_rad_of_dvd`, and `exists_triple_rad` with `rad (b*c) ∣ rad (x₁x₂x₃x₄)` |
| `FourTermABC/LogStar.lean` | `logStar k t = max (log_k t) 1`, truncation lemmas (see the `Real.log` caveat in the file) |
| `FourTermABC/Theorem22.lean` | **the only axiom**: `theorem_2_2` |
| `FourTermABC/Analytic.lean` | `step3_log_ge`, `step3_div`, `step3_combined`, `step4_log` |
| `FourTermABC/Absorption.lean` | `logStar 3 c / log log c → 0`; `∃ C, ∀ c ≥ C, logStar 3 c ≤ τ log log c` |
| `FourTermABC/Step5.lean` | `C0`, `F`, `F = g(log u)` on `[C0,∞)`, `strictMonoOn_F` |
| `FourTermABC/Comparison.lean` | `F_lower`, `F_upper`, `C1`, `F_comparison` |
| `FourTermABC/QuadraticComparison.lean` | `F_le_log`, `g_three_mul_le_hundred`, `F_quadratic_comparison` with explicit crude `C2` |
| `FourTermABC/Assembly.lean` | `rad_pos`, `two_le_rad_of_two_le`, `logStar_three_eq_log_of_C0_le` |
| `FourTermABC/Main.lean` | `main_bound`, i.e. `(★)` |
| `FourTermABC/ConditionalSingleton.lean` | `conditional_triple_bound`, `conditional_triple_bound_rad` (related abstract `(W)`-transfer, not note 20's power-saving lemma) |
| `FourTermABC/N5Basic.lean` | `PairwiseCoprime5`, `maxAbs5`, `maxAbs5_eq`, `natAbs_le_maxAbs5` (n=5 definitions) |
| `FourTermABC/N5Triple.lean` | `natAbs_eq_add_of_add_eq_zero`, `exists_abc_of_add_eq_zero`, `exists_coprime_triple`, `exists_abc_rad_dvd`, `exists_abc_rad_dvd_coprime` |
| `FourTermABC/ConditionalN5.lean` | `conditional_n5_of_abc` (simplified), `conditional_n5_log` (full log return with `d`, `η`), `conditional_n5_log_compare` (explicit `C₀`-comparison hypothesis) |
| `FourTermABC/ConditionalN5Quadratic.lean` | `conditional_n5_log_quadratic` (H1_2 wrapper, `R' = C R²`, uses `F_quadratic_comparison`) |
| `FourTermABC/Corollary2.lean` | `corollary2`, i.e. `log H ≪_ε rad^ε` |
| `FourTermABC/Uniform.lean` | `main_bound_uniform`, `corollary2_uniform` |
| `FourTermABC/Budget.lean` | `step4_log_budget` (note 14) |
| `FourTermABC/UniformD.lean` | `main_bound_uniform_D`, `corollary2_uniform_D` |
| `FourTermABC/UniformAlpha.lean` | `main_bound_uniform_alpha`, `corollary2_uniform_alpha` |
| `FourTermABC/UniformAlphaD.lean` | `main_bound_uniform_alpha_D`, `corollary2_uniform_alpha_D` |

## Main theorems

### `(★)` — `FourTermABC.main_bound`

For a quadruple `x₁ x₂ x₃ x₄ : ℤ` with

- `x₁ + x₂ + x₃ + x₄ = 0`,
- pairwise coprime, all nonzero,
- `H = maxAbs4 x₁ x₂ x₃ x₄ ≥ 2`,
- `τ > 0` and the weakened-pair hypothesis
  `|x₁+x₂| ≤ H / exp((log H)^τ · sqrt(log_2^* H))`,

there is `C > 0` such that

```
log H ≤ exp(C · F(rad(x₁x₂x₃x₄))),
F(u) = (log_3^* u / log_2^* u) · log u.
```

### Corollary 2 — `FourTermABC.corollary2`

Under the same hypotheses, for every `ε > 0` there is `K > 0` such that

```
log H ≤ K · rad(x₁x₂x₃x₄)^ε.
```

## Axioms

```
'FourTermABC.corollary2' depends on axioms:
[propext, Classical.choice, FourTermABC.theorem_2_2, Quot.sound]
```

`theorem_2_2` is Theorem 2.2 of Pasten–Sepúlveda-Manso, taken as an axiom
in `Theorem22.lean`.  It is the only unproved input of the **four-term
development**.  The `n = 5` interfaces in `ConditionalN5.lean` have extra
explicit hypotheses (`(W)` transfer and the `C₀` comparison), which are
not axioms and are not proved there.

## Caveats

1. **Theorem 2.2 is an axiom.**  Everything else in the four-term
   development is proved.  The `n = 5` interfaces have the additional
   explicit inputs noted above.

2. **Uniformity.**  Note 04 states `(★)` and Corollary 2 with constants
   uniform over all quadruples.  `FourTermABC/Uniform.lean` now provides
   exactly this:

   ```
   main_bound_uniform  : ∃ C > 0, ∀ quadruples, log H ≤ exp(C F(R));
   corollary2_uniform  : ∀ ε > 0, ∃ K > 0, ∀ quadruples, log H ≤ K R^ε.
   ```

   The older per-quadruple `main_bound` / `corollary2` remain, but the
   uniform versions are the ones matching note 04.

3. **`logStar` caveat.**  Mathlib's `Real.log` is `log |x|`, and the
   definition `logStar k t = max (iterate log k t) 1` matches the paper's
   truncation for `t ≥ 2`, `k ≤ 3`, which is all that is used.  See the
   docstring of `LogStar.lean`.

## Suggested next steps

1. **Theorem 2.2.**  The only remaining gap of the four-term development;
   research-level.  The `n = 5` case also needs the `(W)` transfer; the
   `C₀` comparison is formalized in `Comparison.lean` and
   `QuadraticComparison.lean`.

2. Optional: a final `abc`-type corollary beyond `log H ≪_ε R^ε`, if
   desired.
