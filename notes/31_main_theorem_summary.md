# Main results and the conditional `n ≥ 5` theorem

This note collects the main results of the project.  It is a summary,
not a new proof.

## 1. The setting

Let `x_1, ..., x_n` be pairwise coprime nonzero integers with

```
x_1 + ... + x_n = 0,        H = max_i |x_i| ≥ 2,
```

and suppose the weakened pair condition: there exist `i<j` with

```
0 < |x_i + x_j| ≤ T(H),
T(H) = H / exp( (log H)^τ (log_2^* H)^α / D(H) ),
```

where `log D(H) = o(log log H)` (or `D ≡ 1`).  The zero-sum pair
`x_i+x_j=0` is **excluded**; for `n=5` the `z=0` case is open
(linear H1_0 has the lower bound `1.86·10^8`; quadratic H1_0_2 is
open; note 38), and for `n≥6` it descends to a subproblem of the open
no-small-pair core (note 33).

The four-term case `n=4` is note 04; the summary concerns `n ≥ 5`.

## 2. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1_2)).**  The linear H1
is **not refuted** (note 37): the valid family
`(1,1,H,-2^a,-3^b)` gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching
`3.7·10^8` (a lower bound on `C`).  The theorem is stated with the
**quadratic** hypothesis

```
(H1_2)   R_bc^+ = rad(a(a+z)) ≤ C R^2,      R = rad(x_1 · ... · x_n),
```

which is **open** and not refuted by that family (`Q=R_bc/R²` is
`≈793`; a finite `Q` does not refute an existential constant).
Assume:

- Theorem 2.2 of Pasten–Sepúlveda-Manso (the only unproved Lean axiom);
- **(H1_2)** as above.

The comparisons `F(CR) ≤ C_1(C) F(R)` (note 34) and
`F(CR^2) ≤ C_2(C) F(R)` (note 39) are **proved**; they are not
hypotheses.

Then there is a constant `C_final` such that

```
log H ≤ exp(C_final F(R)).                                   (31.1)
```

This covers every `n ≥ 5` tuple with a **nonzero** small pair sum.
The partition is chosen using the small pair: `M` is the pair if `H`
is outside it, and the complement if `H` is inside it.

The proof is in note 30: note 29 gives the universal small-singleton
triple, Theorem 2.2 bounds `H` in terms of `R_bc`, and (H1_2) gives
`R_bc≤C R²`; the quadratic comparison of note 39 then replaces
`F(R_bc)` by `C_2(C)F(R)`.

## 3. What is proved without the radical estimate

- **`n = 4`:** note 04, conditional on `theorem_2_2` and the weakened
  pair condition (the `(W)` hypothesis in Lean).
- **`n = 5`, `|J| = 2`, `H` on the pair:** note 06; the theorem
  radical is `rad(ab)≤R`.
- **`|J| = 4` with a small pair containing `H`:** `R_bc=rad(ab)≤R`
  (note 28).
- **Numerical records:** family A `R_bc/R = 3.438 → 8.678 → 29.145`;
  family B `153.374` for the note-24 triple (second `19.694` without
  an `H`-prime filter).  For the **note-29 universal triple** the
  family-B data point gives `R_bc^+/R ≈ 306.7479`, not `153.374`; the latter
  belongs to the different `z=−1` triple.  Linear H1 is **not
  refuted**: note 37 gives the lower bound `3.7·10^8`.  Quadratic H1_2
  is open (`Q≈793` observed; `K` can exceed `2`).
- **`F`-comparisons:** `F(CR)≤C_1(C)F(R)` (note 34) and
  `F(CR^2)≤C_2(C)F(R)` (note 39) are proved on paper; not yet
  Lean-formalized.

These are unconditional in the radical estimate, but still conditional
on Theorem 2.2 and on the pair condition.

## 4. What is conditional / open

- **Theorem 2.2:** an axiom in Lean; a deep theorem in the paper.
- **Linear H1:** **not refuted** (note 37).  The valid family
  `(1,1,H,-2^a,-3^b)` gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching
  `3.7·10^8`; this is a lower bound on `C`.
- **Quadratic H1_2:** **open** and sufficient (note 39); the family's
  quotient `Q=R_bc/R²` is `≈793`; a finite `Q` does not refute H1_2.
- **`z=0`:** if the only small pair has zero sum, the universal
  reduction does not apply.  For `n=5` the linear H1_0
  (`rad(H(H±1))≤CR`) is **not refuted** (note 38 gives the lower bound
  `1.86·10^8`); the quadratic H1_0_2 (`≤C R^2`) is **open** and
  sufficient, so the
  case is open (note 32).  For `n≥6`, note 33 shows that `z=0` with no
  other nonzero small pair **descends to a subproblem** of the open
  no-small-pair core (one-way).
- The Lean interfaces also take `(W)`, `H ≤ c*d`, and
  `d ≤ H^{1-η}` as explicit hypotheses.

## 5. The remaining walls

For the **nonzero** small-pair regime, the combinatorial part for
`n ≥ 5` is complete (note 29): every case reduces to the same triple
and the same **quadratic** estimate `R_bc^+ ≤ C R²`.  The linear H1 is
**not refuted** (lower bound `3.7·10^8`, note 37); the quadratic H1_2
is **open** and sufficient (note 39).  The radical route survives in
quadratic form.

The `z=0` case for `n=5` is **not** closed: linear H1_0 has the lower
bound `1.86·10^8` (note 38), and quadratic H1_0_2 is open; the case
remains open (note 32).  For `n≥6`, note 33 shows
that `z=0` with no other nonzero small pair descends to a subproblem
of the open no-small-pair core (one-way); it is not a new phenomenon,
but it is not proved.

Linear H1/H1_0 are **not refuted**; notes 37/38 give only the lower
bounds `3.7·10^8` and `1.86·10^8`.  `Q=R_bc/R²` reaches only `≈793`
(H1) and `≈23`
(H1_0); a finite `Q` does not refute an existential constant, so the
quadratic H1_2/H1_0_2 are not refuted.  The `306.7479` data point is
not a uniform linear bound.  The radical route survives in quadratic
form; the no-small-pair / full abc-type input is the alternative.

## 6. Lean status

```
lake build: 6675 jobs, no sorry.
Only axiom: FourTermABC.theorem_2_2.
#print axioms: [propext, Classical.choice, theorem_2_2, Quot.sound].
```

The formalized part covers `n = 4`, the abstract triple transfer, the
`n = 5` reduction (`N5Basic`, `N5Triple`), and the Step-5 interfaces
`conditional_n5_log` and `conditional_n5_log_compare`.  The quadratic
comparison `F(C R²)≤C₂(C)F(R)` is formalized in
`QuadraticComparison.lean` with a crude explicit constant, and
`ConditionalN5Quadratic.lean` wraps it as
`conditional_n5_log_quadratic` for `R'=C R²`.  The general
`n ≥ 5` reduction of note 29 and the conditional theorem of note 30
are on paper, not yet in Lean.

## 7. Honest assessment

- The project does **not** prove abc or the full weakened `abcd`
  condition.
- It gives a combinatorial reduction of the nonzero-small-pair
  `n ≥ 5` regime to one radical estimate; the **linear** H1 is not
  refuted (lower bound `3.7·10^8`, note 37), while the **quadratic**
  H1_2 is open and sufficient (note 39).  The Lean development covers
  `n=4` and the `n=5` interfaces.
- Linear H1/H1_0 are not refuted; they only have the lower bounds
  `3.7·10^8`/`1.86·10^8` (notes 37/38).  Quadratic H1_2/H1_0_2 are
  **open** and not refuted (`Q≤793` observed).  A proof of H1_2 would
  be a research-level uniform S-unit/radical result (note 40).  The
  radical route survives in quadratic form; the no-small-pair / full
  abc-type input is the alternative.
