# 11. Lean plan: the analytic chain (Steps 3–5)

**Status:** partially implemented (session 3): `logStar`, the Theorem 2.2
axiom, and Steps 3–4 in logarithmic form are done; the hard analytic part
(absorption, monotonicity of `F`, Corollary 2) is not.

## What is already formalized

- `lean/FourTermABC/Reduction.lean`: Step 1 (`exists_triple`).
- `lean/FourTermABC/Radical.lean`: `rad` and `exists_triple_rad`
  (`R' | R`).
- `lean/FourTermABC/LogStar.lean`: `logStar` and basic truncation lemmas.
- `lean/FourTermABC/Theorem22.lean`: Theorem 2.2 as a clearly marked
  axiom.
- `lean/FourTermABC/Analytic.lean`: Steps 3–4 in logarithmic form
  (`step3_combined`, `step4_log`), plus the `κ`-parameterized variants
  `step3_combined_with_kappa`, `step4_log_of_step3`,
  `step4_log_with_kappa`.
- `lean/FourTermABC/Absorption.lean`: absorption
  (`logStar 3 c / log log c → 0`, and `logStar 3 c ≤ τ log log c`
  eventually).
- `lean/FourTermABC/Step5.lean`: `C0`, `F`, `F = g(log u)` on
  `[C0, ∞)`, and `F` strictly increasing on `[C0, ∞)`.
- `lean/FourTermABC/Comparison.lean`: `F(R') ≤ C1 F(R)` for
  `2 ≤ R' ≤ R`, with explicit `C1` (no compactness).
- `lean/FourTermABC/Assembly.lean`: auxiliary lemmas for the final
  theorem (`0 < rad z`, `2 ≤ rad (m : ℤ)` for `2 ≤ m`,
  `log (log_2^* c) = log_3^* c` on `c ≥ C0`).
- `lean/FourTermABC/Main.lean`: the final theorem `main_bound`, i.e.
  `(★)`.
- `lean/FourTermABC/Corollary2.lean`: `corollary2`,
  `(★) ⇒ log H ≪_ε rad^ε`.
- `lean/FourTermABC/Uniform.lean`: `main_bound_uniform`,
  `corollary2_uniform` — the same constants for all quadruples.
- `lean/FourTermABC/Budget.lean`: `step4_log_budget` — the analytic
  budget step of note 14.
- `lean/FourTermABC/UniformD.lean`: `main_bound_uniform_D`,
  `corollary2_uniform_D` — the full `D`-general theorem of note 14.
- `lean/FourTermABC/UniformAlpha.lean`: `main_bound_uniform_alpha`,
  `corollary2_uniform_alpha` — the `α`-general theorem of note 08.
- `lean/FourTermABC/UniformAlphaD.lean`: `main_bound_uniform_alpha_D`,
  `corollary2_uniform_alpha_D` — the combined `(α, D)` theorem of note 15.

So the combinatorial reduction, the radical interface, `log_k^*`, the
Theorem 2.2 axiom, Steps 3–4, the absorption step, the monotonicity of
`F`, the comparison, the auxiliary assembly lemmas, `(★)`, Corollary 2,
and the uniform forms of both are done. The only unproved mathematical
input of this four-term development is the axiom `theorem_2_2`.

## `log_k^*` (implemented)

Done in `lean/FourTermABC/LogStar.lean`:

```lean
noncomputable def logStar (k : ℕ) (t : ℝ) : ℝ :=
  max (Nat.iterate Real.log k t) 1
```

Proved:

- `1 ≤ logStar k t` and `0 < logStar k t`;
- unfolding for `k = 0, 1, 2, 3`;
- `logStar k t = 1` when the iterate is `≤ 1`, and
  `logStar k t = log_k t` when the iterate is `≥ 1`;
- `logStar (k+1) t = Real.log (logStar k t)` when both relevant iterates
  are `≥ 1`;
- `logStar 3 t = Real.log (logStar 2 t)` under the explicit hypotheses
  `1 ≤ log (log t)` and `1 ≤ log (log (log t))`.

Potential issue handled: Mathlib's `Real.log` is a junk value (`0`) on
non-positive inputs.  The `max ... 1` masks this and matches the paper's
truncation convention (undefined ⇒ 1).  The `rfl` proofs had to be replaced
by `simp [logStar]` because exported theorems in Lean's `module` mode may
not rely on unfolding a definition without exposing it; the current proofs
compile.

## Theorem 2.2 as a clearly marked axiom (implemented)

Implemented in `lean/FourTermABC/Theorem22.lean` as
`FourTermABC.theorem_2_2`, with `κ` existential. The exact interface, with
`R' = rad (b * c)`:

```lean
axiom theorem_2_2
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop : ...) (hab : a + b = c) :
    Real.log ((c : ℝ) / a) / logStar 2 c ≤
      Real.exp (κ * (logStar 3 (rad ((b * c : ℕ) : ℤ)) /
                     logStar 2 (rad ((b * c : ℕ) : ℤ))) *
                Real.log (rad ((b * c : ℕ) : ℤ)))
```

The constant `κ` should be a parameter or an existential constant, and the
axiom must be marked in `lean/README.md` as an assumption, not a proved
theorem.

## Analytic chain (Steps 3–5)

1. `(W)` ⇒ `log (c/a) ≥ (log c)^τ * sqrt (logStar 2 c)` — done
   (`step3_log_ge`).
2. Divide by `logStar 2 c`; apply Theorem 2.2 — done
   (`step3_div`, `step3_combined`).
3. Take logs:
   `τ log log c - (1/2) log (logStar 2 c) ≤ ...` — done (`step4_log`).
4. Absorb `logStar 3 c = o (log log c)` and get `C_δ` — done
   (`Absorption.lean`).
5. Monotonicity of
   `F u = (logStar 3 u / logStar 2 u) * Real.log u` — done
   (`Step5.lean`); the comparison `F R' ≤ C1 F R` for `2 ≤ R' ≤ R`
   — done (`Comparison.lean`, explicit constants).
6. Corollary 2: `(★)` ⇒ `log H ≪_ε rad^ε` — **not done**.

## Real-analysis ingredients

- `Real.log` monotonicity, `Real.log_le_log`, `Real.exp_log`, etc.
- `Filter.Tendsto` for `logStar 3 c / Real.log (Real.log c) → 0`.
- Monotonicity of `F` via the derivative of
  `g t = t * Real.log (Real.log t) / Real.log t` on `(1, ∞)`.
- Compactness on `[2, C_0]` for the constants `c_0, M_0`.
- Asymptotics / `IsBigO` for the final corollary.

## Effort

This is much larger than the reduction: likely a multi-session project.
The reduction, `rad` interface, `logStar`, the Theorem 2.2 axiom,
Steps 3–4, the absorption, the monotonicity of `F`, the comparison, the
auxiliary assembly lemmas, the final theorem `(★)`, Corollary 2, and the
uniform forms are done. The only unproved mathematical input of this
four-term development is `theorem_2_2`.

See `notes/13_lean_formalization_summary.md` for the module map, exact
statements, and the uniformity caveat on `corollary2`.

## References

- `notes/04_four_term_weakened.md`, Steps 3–5 and Corollary 2.
- `notes/10_lean_reduction_plan.md`.
- `lean/FourTermABC/Reduction.lean`, `lean/FourTermABC/Radical.lean`.
