# H1_poly: numerical records for Q_A

Date: 2026-12-11.  Status: numerical evidence, not a proof.

## 1. Definition

For the zero-pair family `(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`,

```
R = 6 rad(H),   R_bc = rad(H) rad(H+1),
Q = R_bc / R^2 = rad(H+1)/(36 rad(H)).
```

For a polynomial radical bound `H1_A` (`R_bc <= C R^A`) the relevant
record is

```
Q_A := R_bc / R^A = Q / R^(A-2).
```

If `Q_A` grows without bound for every fixed `A`, then H1_poly is
false.  If it stays bounded for some `A`, that is evidence for H1_A.

## 2. Data

Source: `computations/results_H1_0_2.txt`, valid rows only
(`minpair > T(H)`), restricted to `H > 10^10` (1113 rows).  Maxima:

```
A    max Q_A          at
2    23.3611          H = 1130892687385  (a,b)=(40,22)
3    4.2105e-09       H = 17180400625    (a,b)=(34,12)
4    5.1057e-18       H = 17180400625
5    6.1913e-27       H = 17180400625
```

For `A=2` the maximum is the known record `23.36` at `(40,22)`.
For `A>=3` the maximum is already tiny and decreases by many orders of
magnitude per unit of `A`.

## 3. 5-adic ladder scaling

On the 5-adic ladder `5^m | H`, with `H` of size `2^a`, the exponent
`m` grows only logarithmically in `a` (the congruence period is
`4*5^(m-1)`).  Thus `rad(H) = H/Z(H)` is at least
`H/5^(m-1)`, but `5^m` is polynomial in `a`, while `H` is exponential
in `a`.  Hence

```
Q_A <= rad(H+1) / (36 rad(H) R^(A-2))
```

decays roughly like a power of `H` for `A>=3`, unless `H+1` has an
unusually large squarefull part.  The 5-adic ladder alone does not
produce growth of `Q_A`.

## 4. What this does and does not show

- It does **not** prove H1_A for any `A`.  Finite records cannot
  establish an existential constant.
- It gives no counterexample to H1_poly: on the scanned range `Q_A`
  decreases rapidly with `A`.
- The only way to get a counterexample is an infinite family with
  `rad(H)` very small and `rad(H+1)` very large simultaneously;
  the 5-adic ladder controls the first but not the second.

Recommendation: treat H1_poly as open; the numerical data are
consistent with it, but say nothing decisive.
