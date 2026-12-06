# Lean audit findings (2026-12-06)

A hostile audit of the `N5Tuple` chain found that the formal statement is
a per-instance wrapper, not the paper's uniform conditional `n=5`
theorem.  The proof term is sound (build succeeds, no `sorry`, only
`theorem_2_2` as an axiom), but the statement needs repair.

## FIXED: per-instance constant

The old `conditional_n5_tuple` had the binder order

```
∀ tuple H R ..., hypotheses → ∃ C', log H ≤ exp(C' F R).
```

so `C'` could depend on `H`, `R`, and the tuple.  This was repaired in
`N5UniformTuple.conditional_n5_tuple_uniform_full`:

```
∃ Cfinal, 0 < Cfinal ∧ ∀ R R' tuple ..., log H ≤ exp(Cfinal F R).
```

The constant comes from `ConditionalTripleUniform.conditional_triple_bound_uniform`,
then `N5Uniform.conditional_n5_triple_const` and the pair wrapper; it is
`(Ctriple*C2(C₀))/τ²`.

## FIXED: three-factor radical vs H1_2

The old formal hypothesis was

```
rad(z·x₀·(z-x₀)) ≤ R' = C₀ R²,
```

which is `rad(z)·R_bc` (up to gcd), not the paper's two-factor

```
R_bc^+ = rad(a(a+z)) ≤ C R².
```

This was repaired: `conditional_n5_triple` now takes
`rad(X·Y) ≤ R'`, `exists_abc_small_Z` returns
`b*c = X.natAbs*Y.natAbs`, and the assembly uses
`conditional_triple_bound` (two-factor) instead of
`conditional_triple_bound_rad`.  The wrapper now assumes the
corresponding `rad(x₀·(z-x₀)) ≤ R'` and derives the divided
two-factor bound.  The statement is still a per-instance schema
(next item).

## MAJOR: `R` is free; five-term data unused

The theorem does not require

```
R = rad(x₀x₁x₂x₃x₄),
```

and the hypotheses `x₀+...+x₄=0`, pairwise coprimality, `H=maxAbs5`,
`z=x₀+x₁+x₂` are unused.  Fix: add the radical identity and derive
the pair data.

## MAJOR: exact `R' = C₀R²`

The formal hypothesis requires a natural `R'` exactly equal to the real
`C₀R²`; the paper has an inequality.  Fix: use an explicit comparison
hypothesis as in `conditional_n5_log_compare`.

## MAJOR: scope

Only `H` off the small pair and `z≠0` is covered.  The `z=0` case is a
separate H1_0_2 problem (note 50); the `H`-on-pair case is note 06.

## W monotonicity

The Lean chain assumes `MonotoneOn (Wscale τ)`; it is not derived.
The paper proof in note 49 is valid for the monotonicity part and for
the transfer under the extra threshold `C ≤ H/g`; the earlier false
"enlarge C so exp(E(C))≥C" step has been removed.  Lean should either
prove the scalar bound or state the paper threshold explicitly.

## What is correct

- `small_after_division`, `exp_Wexp_le_of_g_small`,
  `W_of_small_pair_of_monotone`, `conditional_n5_log_T`, and
  `logH_bound_of_X_lower` have correct algebra.
- No `sorry`; only `theorem_2_2` is an axiom.
- The derivative computation for `Wscale` is correct.

## Repair order

1. ~~Make the constant uniform (or explicitly state per-instance).~~ Done
   (`conditional_n5_tuple_uniform_full`).
2. ~~Replace the three-factor radical by two-factor H1_2.~~ Done.
3. Add `R = rad(tuple)` and use the five-term data.
4. Add the missing cases (`z=0`, `H` on the pair).
5. Formalize or state the W threshold.
