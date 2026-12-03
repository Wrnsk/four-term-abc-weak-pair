# Main results and the conditional `n ≥ 5` theorem

This note collects the main results of the project in one place.  It is
a summary, not a new proof.

## 1. The setting

Let `x_1, ..., x_n` be pairwise coprime nonzero integers with

```
x_1 + ... + x_n = 0,        H = max_i |x_i|,
```

and suppose the weakened pair condition: for every pair `i,j`,

```
|x_i + x_j| ≤ T(H),
T(H) = H / exp( (log H)^τ (log_2^* H)^α / D(H) ).
```

The four-term case `n=4` is the main theorem of note 04; the present
summary concerns `n ≥ 5`.

## 2. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1), (H2)).**  Assume:

- Theorem 2.2 of Pasten–Sepúlveda-Manso (the only unproved Lean axiom);
- **(H1)** there is a constant `C` such that for the universal triple
  of note 29,
  ```
  R_bc = rad(a(a+z)) ≤ C R,        R = rad(x_1 · ... · x_n),
  ```
  or the weaker `R_bc ≤ R^{1+o(1)}`;
- **(H2)** in the constant form, `F(C R) ≤ C_1(C) F(R)` for `R ≥ 2`
  (not needed in the `o(1)` form).

Then there is a constant `C_2` such that

```
log H ≤ exp(C_2 F(R)).                                       (31.1)
```

In particular, the weakened `abcd` condition holds for every `n ≥ 5`.

The proof is in note 30: note 29 gives the universal small-singleton
triple, Theorem 2.2 bounds `H` in terms of `R_bc`, and (H1)+(H2)
replace `R_bc` by `R`.

## 3. What is unconditional

- **`n = 4`:** the four-term theorem is proved in note 04 and
  formalized in Lean, conditional only on `theorem_2_2`.
- **`n = 5`, `|J| = 2`:** note 06, conditional on Theorem 2.2.
- **`|J| = 4` with a small pair containing `H`:** the theorem applies
  with `R_bc = rad(ab) ≤ R`; no radical estimate is needed (note 28).
- **Numerical records:** family A `R_bc/R = 3.438 → 8.678 → 29.145`;
  family B `153.374` (second `19.694` without an `H`-prime filter).
  These are computations, not proofs.

## 4. What is conditional

- **Theorem 2.2:** an axiom in Lean; a deep theorem in the paper.
- **(H1):** the uniform radical estimate.  This is the S-unit-type
  problem of notes 19/26.  Fixed `S` gives `C(S)`, not a uniform `C`.
- **(H2):** the compactness comparison; a separate analytic input.
- The Lean interfaces also take `(W)`, `H ≤ c*d`, and
  `d ≤ H^{1-η}` as explicit hypotheses.

## 5. The single remaining wall

The combinatorial part for `n ≥ 5` is complete (note 29): every case
reduces to the same triple and the same estimate `R_bc ≤ C R`.  The
only mathematical gap is (H1).

The data give `C ≥ 153.374`; the `o(1)` version
`R_bc ≤ R^{1+o(1)}` is not refuted (the examples have exponents
`≈1.055` and `≈1.185`).  Whether a uniform constant exists is open.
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

- The project does **not** prove the abc conjecture or the full
  weakened `abcd` condition.
- It gives a complete combinatorial reduction of `n ≥ 5` to one
  radical estimate, plus a conditional theorem, numerical evidence,
  and a Lean development for `n = 4` and the `n = 5` interfaces.
- The remaining gap is a deep number-theoretic estimate, not a missing
  case split or a formalization detail.
