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
(H1_0 is **false**, note 38: valid zero-pair family), and for `n≥6` it
descends to a subproblem of the open no-small-pair core (note 33).

The four-term case `n=4` is note 04; the summary concerns `n ≥ 5`.

## 2. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1)).**  H1 is **false**
(note 37): the valid family `(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, has
`H` off every small pair and gives `R_bc^+/R = rad(2^a+3^b)/6`,
reaching `3.7·10^8` at `a=30,b=19`.  The theorem cannot be applied.
(Note 36's family was a partition artifact.)  Assume:

- Theorem 2.2 of Pasten–Sepúlveda-Manso (the only unproved Lean axiom);
- **(H1)** there is a constant `C` such that for the universal triple
  of note 29 (chosen nonzero small pair),
  ```
  R_bc^+ = rad(a(a+z)) ≤ C R,        R = rad(x_1 · ... · x_n),
  ```
  or: for every `ε>0`, `R_bc^+ ≤ R^{1+ε}`.

The comparison `F(CR) ≤ C_1(C) F(R)` (formerly (H2)) is **proved** in
note 34; it is not a hypothesis.

Then there is a constant `C_2` such that

```
log H ≤ exp(C_2 F(R)).                                       (31.1)
```

This covers every `n ≥ 5` tuple with a **nonzero** small pair sum.
The partition is chosen using the small pair: `M` is the pair if `H`
is outside it, and the complement if `H` is inside it.

The proof is in note 30: note 29 gives the universal small-singleton
triple, Theorem 2.2 bounds `H` in terms of `R_bc`, and (H1)+the
comparison of note 34
replace `R_bc` by `R`.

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
  belongs to the different `z=−1` triple.  H1 is **false** (note 37);
  the huge ratios in note 36 are a partition artifact, but the valid
  family `(1,1,H,-2^a,-3^b)` gives `rad(2^a+3^b)/6`.
- **`F`-comparison:** `F(CR)≤C_1(C)F(R)` is proved in note 34 (paper
  level; not yet Lean-formalized).

These are unconditional in the radical estimate, but still conditional
on Theorem 2.2 and on the pair condition.

## 4. What is conditional / open

- **Theorem 2.2:** an axiom in Lean; a deep theorem in the paper.
- **(H1):** **false** (note 37).  The valid family
  `(1,1,H,-2^a,-3^b)` has `H` off every small pair and gives
  `R_bc^+/R = rad(2^a+3^b)/6`, reaching `3.7·10^8`.
- **`z=0`:** if the only small pair has zero sum, the universal
  reduction does not apply.  For `n=5` the auxiliary estimate H1_0
  (`rad(H(H±1))≤CR`) is **false** (note 38, valid zero-pair family), so
  the case is open (note 32); the naive Theorem 2.2 application to the
  remaining triple
  bounds only `c/a`, not `H`.  For `n≥6`, note 33 shows that `z=0` with no other
  nonzero small pair **descends to a subproblem** of the open
  no-small-pair core (one-way).
- The Lean interfaces also take `(W)`, `H ≤ c*d`, and
  `d ≤ H^{1-η}` as explicit hypotheses.

## 5. The remaining walls

For the **nonzero** small-pair regime, the combinatorial part for
`n ≥ 5` is complete (note 29): every case reduces to the same triple
and the same estimate `R_bc^+ ≤ C R`.  This estimate H1 is **false**
(note 37); the comparison is proved, but the radical route cannot
close the nonzero-small-pair case.

The `z=0` case for `n=5` is **not** closed: H1_0 is **false**
(note 38, valid zero-pair family), so the case is open (note 32).
For `n≥6`, note 33 shows
that `z=0` with no other nonzero small pair descends to a subproblem
of the open no-small-pair core (one-way); it is not a new phenomenon,
but it is not proved.

H1 is false: the valid family `(1,1,H,-2^a,-3^b)`,
`H=2^a+3^b-2`, has `H` off every small pair and gives
`R_bc^+/R = rad(2^a+3^b)/6`, reaching `3.7·10^8` at `a=30,b=19`.
The `306.7479` data point is not a uniform bound.  H1_0 is also false:
the valid family `(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`, gives
`rad(2^a+3^b+1)/6`, reaching `1.86·10^8`.  The entire radical route for
`n≥5` is dead; only the no-small-pair / full abc-type input remains.

## 6. Lean status

```
lake build: 6671 jobs, no sorry.
Only axiom: FourTermABC.theorem_2_2.
#print axioms: [propext, Classical.choice, theorem_2_2, Quot.sound].
```

The formalized part covers `n = 4`, the abstract triple transfer, the
`n = 5` reduction (`N5Basic`, `N5Triple`), and the Step-5 interfaces
`conditional_n5_log` and `conditional_n5_log_compare`.  The general
`n ≥ 5` reduction of note 29 and the conditional theorem of note 30
are on paper, not yet in Lean.

## 7. Honest assessment

- The project does **not** prove abc or the full weakened `abcd`
  condition.
- It gives a combinatorial reduction of the nonzero-small-pair
  `n ≥ 5` regime to one radical estimate (H1), which is **false**
  (note 37), plus a Lean development for `n=4` and the `n=5`
  interfaces.
- H1 and H1_0 are both **false** (notes 37/38); the only remaining
  route is the no-small-pair / full abc-type input.  Note 36's ratios
  are a partition artifact, while notes 37/38 are valid families.
