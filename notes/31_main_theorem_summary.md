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
(H1_0 is false, note 35; see note 32), and for `n≥6` it descends to
a subproblem of the open no-small-pair core (note 33).

The four-term case `n=4` is note 04; the summary concerns `n ≥ 5`.

## 2. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1)).**  **Warning: H1 is
false (note 36);** the theorem is logically conditional but cannot be
applied to close the case.  Assume:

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
  belongs to the different `z=−1` triple.  But H1 is false (note 36),
  so this data point is not a viable uniform bound.
- **`F`-comparison:** `F(CR)≤C_1(C)F(R)` is proved in note 34 (paper
  level; not yet Lean-formalized).

These are unconditional in the radical estimate, but still conditional
on Theorem 2.2 and on the pair condition.

## 4. What is conditional / open

- **Theorem 2.2:** an axiom in Lean; a deep theorem in the paper.
- **(H1):** **false** (note 36).  The family
  `(1,1,2^m,-1,-(2^m+1))` gives `R_bc^+/R = rad(2^m+3)/2`, reaching
  `17 179 869 185.5` at `m=35` and growing.  The uniform radical route
  is dead.
- **`z=0`:** if the only small pair has zero sum, the universal
  reduction does not apply.  For `n=5` the auxiliary estimate H1_0
  (`rad(H(H±1))≤CR`) is **false** (note 35), so the case is open
  (note 32); the naive Theorem 2.2 application to the remaining triple
  bounds only `c/a`, not `H`.  For `n≥6`, note 33 shows that `z=0` with no other
  nonzero small pair **descends to a subproblem** of the open
  no-small-pair core (one-way).
- The Lean interfaces also take `(W)`, `H ≤ c*d`, and
  `d ≤ H^{1-η}` as explicit hypotheses.

## 5. The remaining walls

For the **nonzero** small-pair regime, the combinatorial part for
`n ≥ 5` is complete (note 29): every case reduces to the same triple
and the same estimate `R_bc^+ ≤ C R`.  The only mathematical gap there
is (H1), which is **false** (note 36); the comparison is proved.

The `z=0` case for `n=5` is **not** closed: H1_0
(`rad(H(H±1))≤CR`) is false (note 35), so the case is open (note 32).  For `n≥6`, note 33 shows
that `z=0` with no other nonzero small pair descends to a subproblem
of the open no-small-pair core (one-way); it is not a new phenomenon,
but it is not proved.

H1 is false: the universal-triple family gives `C ≥ 17 179 869 185.5`
and grows.  The `R^{1+ε}` version also fails along that family.  The
family-A `29.145` example has
exponent `≈1.055`, the note-24 `153.374` example (`R_bc`) `≈1.185`,
and the universal-triple `306.7479` example (`R_bc^+`) `≈1.210`.
Whether a uniform constant exists is open.
This is the S-unit/Ramanujan–Nagell wall of notes 25/26.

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
  (note 36), plus a Lean development for `n=4` and the `n=5`
  interfaces.
- The remaining route is the no-small-pair problem / full abc-type
  input.  H1 and H1_0 are false; `n=5,z=0` is open; `n≥6,z=0` descends
  to a subproblem of no-small-pair.
