# Status and next steps (decision-oriented)

Historical snapshot: 2026-12-04 (current status: 6743 jobs, tag
v1.5.0).  Lean: `lake build` 6675 jobs at that time, no `sorry`; only
axiom `FourTermABC.theorem_2_2`.  The quadratic comparison
`F(C R²)≤C₂(C)F(R)` is formalized with a crude explicit constant in
`QuadraticComparison.lean`.

This note is a map, not a proof.  It records what is unconditional,
what is conditional, what is only a lower bound, and what has been
retracted.

## 1. Unconditional

- `n = 4`: note 04 + Lean, conditional only on Theorem 2.2 and the
  weakened pair condition.
- `n = 5`, `|J| = 2`, `H` on the pair: note 06, `R_bc = rad(ab) ≤ R`.
- `|J| = 4` with a small pair containing `H`: note 28,
  `R_bc = rad(ab) ≤ R`.
- `F(C R) ≤ C_1(C)F(R)`: note 34.
- `F(C R²) ≤ C_2(C)F(R)`: note 39.
- Theorem 2.2 uses `rad(bc)`, not `rad(abc)`.

## 2. Conditional

- `n ≥ 5` with a **nonzero** small pair and `H` off every small pair:
  Theorem 2.2 + `H1_2: R_bc^+ ≤ C R²` imply
  `log H ≤ exp(C F(R))` (note 30).
- `n = 5`, `z = 0`: the same with `H1_0_2: rad(H(H±1)) ≤ C R²`.
- The linear `H1`/`H1_0` are **false**: Evertse's `S`-unit theorem
  makes the ratios unbounded (note 42).  The numerical lower bounds
  `3.7·10^8`/`1.86·10^8` are only the first records.

## 3. Open / numerical evidence

- `H1_2`/`H1_0_2` are open and sufficient.
- The certified record is `Q = R_bc/R² ≥ 4335.13` at
  `(a,b)=(300,180)` (note 42).  The older `Q=793.36` at
  `(1,1,H,-2^18,-3^13)`, `H=1 856 465 = 5·13^5`, is now only a
  secondary record; `K=3.119` there.
- `K > 2` does **not** refute `H1_2`: the hypothesis is existential in
  `C`; only **unbounded `Q`** would refute it.
- Scans up to `a,b≤60` stayed at `Q≈793`; the `(300,180)` tuple
  breaks that plateau.  The data are consistent with slow growth, not
  with a certified bound.

## 4. Retracted / failed routes

- The note 35/36 families are partition artifacts: `H` lies on another
  small pair.  The valid linear counterexamples are notes 37/38, and
  the unboundedness proof is note 42.
- The earlier "linear H1/H1_0 are not refuted" correction was itself
  superseded: Evertse's theorem makes them false.
- `K > 2` is not a counterexample to `H1_2`.
- The linear radical route is dead; the quadratic route is the
  surviving conditional line, with `Q≥4335.13`.

## 5. The obstruction to proving H1_2

`H1_2` contains the uniform bound

```
rad(2^a+3^b) / rad(2^a+3^b-2) ≤ 36 C,
```

a uniform S-unit/radical problem; trivial size bounds, one-sided abc
estimates, and fixed-`S` finiteness do not suffice (note 40).  A proof
would be research-level, not a missing case split or a Lean gap.

## 6. What would count as "bombing abc"

- A valid `n ≥ 5` tuple violating the weakened `abcd` condition, or
- a family with **unbounded `Q`** (killing `H1_2` and the quadratic
  route), or
- a proof that the linear `H1`/`H1_0` ratios are unbounded.

A finite `Q`, a finite ratio, or `K>2` does **not** count.

## 7. Next steps, ranked by expected value

1. **B (attempted, negative):** a CRT construction forces
   `p^m | H` for every `m`, but does not control `rad(H+2)`; the
   computed `Q` lower bounds are negligible (note 43).  To refute
   H1_2 one needs a squarefree-values lower bound for `2^a+3^b` on the
   CRT sequence, which is the same wall.  Further scans can still
   break the `4335` record, but not settle H1_2.
2. **A (completed):** note 39's `F(C R²)≤C₂(C)F(R)` is formalized in
   `QuadraticComparison.lean` (crude constant); the H1_2 wrapper is
   `ConditionalN5Quadratic.lean`.
3. **C (mathematical, risky; likely abc-hard):** a weak polynomial
   bound `R_bc≤C R^K` for fixed `K`.  Unconditional radical lower
   bounds are only logarithmic (Stewart–Tijdeman), so this is not a
   shortcut; test it only as a conjecture against `Q` data.
4. **D (speculative):** study the extremal family `2^a+3^b-2` for
   parametric smooth `H`; only with a concrete identity.

Do not start another grand reduction to abc; freeze the conditional
line and keep new work independent.
