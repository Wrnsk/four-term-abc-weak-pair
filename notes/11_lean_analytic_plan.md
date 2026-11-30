# 11. Lean plan: the analytic chain (Steps 3–5)

**Status:** plan, session 3. Not implemented. Not a mathematical note.

## What is already formalized

- `lean/FourTermABC/Reduction.lean`: Step 1 (`exists_triple`).
- `lean/FourTermABC/Radical.lean`: `rad` and `exists_triple_rad`
  (`R' | R`).

So the combinatorial reduction and the radical interface are done. What
remains is the analytic part of note 04.

## Next: `log_k^*`

Define the truncated iterated logarithm in Lean:

```lean
noncomputable def logStar (k : ℕ) (t : ℝ) : ℝ :=
  max (Nat.iterate Real.log k t) 1
```

Prove:

- `1 ≤ logStar k t`;
- `logStar 1 t = max (Real.log t) 1`, and similarly for `k = 2, 3`;
- on the region where the iterated logarithm is defined and `≥ 1`,
  `logStar k t = log_k t`;
- continuity and positivity where needed.

Potential issue: Mathlib's `Real.log` is a junk value (`0`) on non-positive
inputs.  The `max ... 1` masks this, and matches the paper's truncation
convention (undefined ⇒ 1).  This should be checked carefully.

## Theorem 2.2 as a clearly marked axiom

The exact interface, with `R' = rad (b * c)`:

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

1. `(W)` ⇒ `log (c/a) ≥ (log c)^τ * sqrt (logStar 2 c)`.
2. Divide by `logStar 2 c`; apply Theorem 2.2.
3. Take logs:
   `τ log log c - (1/2) log (logStar 2 c) ≤ ...`.
4. Absorb `logStar 3 c = o (log log c)` and get `C_δ`.
5. Monotonicity of
   `F u = (logStar 3 u / logStar 2 u) * Real.log u` and the comparison
   `F R' ≤ C_1 F R` (for `2 ≤ R' ≤ R`) give `(★)`.
6. Corollary 2: `(★)` ⇒ `log H ≪_ε rad^ε`.

## Real-analysis ingredients

- `Real.log` monotonicity, `Real.log_le_log`, `Real.exp_log`, etc.
- `Filter.Tendsto` for `logStar 3 c / Real.log (Real.log c) → 0`.
- Monotonicity of `F` via the derivative of
  `g t = t * Real.log (Real.log t) / Real.log t` on `(1, ∞)`.
- Compactness on `[2, C_0]` for the constants `c_0, M_0`.
- Asymptotics / `IsBigO` for the final corollary.

## Effort

This is much larger than the reduction: likely a multi-session project.
The reduction and `rad` interface are the parts where formalization catches
the most errors (signs, cases, coprimality, divisibility); the analytic
chain is mostly real analysis and can be deferred without affecting the
correctness of the notes.

## References

- `notes/04_four_term_weakened.md`, Steps 3–5 and Corollary 2.
- `notes/10_lean_reduction_plan.md`.
- `lean/FourTermABC/Reduction.lean`, `lean/FourTermABC/Radical.lean`.
