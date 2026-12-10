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

Source: `computations/results_H1_0_2.txt`, all valid rows
(`minpair > T(H)`, 1342 rows, `H` up to about `2.6e25`).  Maxima:

```
A    max Q_A over all valid rows    at
2    23.3611 (in this file)          H=1130892687385, (a,b)=(40,22)
3    4.8148e-03                      H=25, (a,b)=(4,2)
4    1.6049e-04                      H=25
5    5.3498e-06                      H=25
```

The `A=2` record in this file is `23.36`; the current global record is
`86.8055` at `(98,64)`, which lies outside this file's `a <= 84` range
(note 61).  For `A>=3` the maxima occur at tiny `H`; restricting to
`H > 10^10` makes them look even smaller.  Both are cut-off artifacts.

For `A>=3` the scanned records decrease with `A`; this is consistent
with H1_A but does not prove it.

## 3. 5-adic ladder scaling

Write `Z(H)=H/rad(H)`.  On the 5-adic ladder `5^m | H` one has
`Z(H) >= 5^(m-1)`, i.e. `rad(H) <= H/5^(m-1)`.  Substituting into
`Q_A`,

```
Q_A = rad(H+1) Z(H)^(A-1) / (36 * 6^(A-2) * H^(A-1)).
```

For `A=2` this is essentially `rad(H+1) Z(H)/(36H)`, which grows with
`Z(H)`; the ladder therefore *raises* `Q_2`, not lowers it.

For `A>=3`, if `rad(H+1)` is of size `H`, then

```
Q_A ~ Z(H)^(A-1) / H^(A-2).
```

The ladder examples have `Z(H)=5^(m-1)` with `m` growing very slowly
compared with `a` (the verified range is `m<=8` at `a` up to 3471);
then `Q_A` decays.  But no theorem says that `m` cannot grow faster,
and no infinite balanced ladder is known (note 61).  So the scaling
argument is heuristic, not a proof.

## 4. What this does and does not show

- It does **not** prove H1_A for any `A`.  Finite records cannot
  establish an existential constant.
- It gives no counterexample to H1_poly: on the scanned range `Q_A`
  does not grow with `H` for `A>=3`.
- The dangerous regime is `rad(H)` very small and `rad(H+1)` very
  large simultaneously; the 5-adic ladder controls the first only
  conditionally, and does not control the second.

Recommendation: treat H1_poly as open; the numerical data are
consistent with it, but say nothing decisive.
