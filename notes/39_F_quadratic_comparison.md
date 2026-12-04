# The quadratic `F`-comparison

Note 34 proved `F(C R) ≤ C_1(C) F(R)`.  For the quadratic radical
hypothesis we need the same with `C R^2`:

```
(Q)   F(C R^2) ≤ C_2(C) F(R)        (R ≥ 2, C ≥ 1).
```

This note proves (Q) on paper.

## 1. Asymptotic

For `u → ∞`, write

```
h(u) := log_3^*(u) / log_2^*(u) = log log log u / log log u,
F(u) = h(u) · log u.
```

The prefactor `h(u) → 0`, so `F(u) = o(log u)`; it is **not** true
that `F(u) ~ log u`.  What is true is that `h(CR²)/h(R) → 1`, because
`log log(CR²) = log log R + o(1)` and hence the triple logarithm
changes by `o(1)`.  Therefore

```
F(C R^2)/F(R)
  = [log(C R^2)/log R] · [h(CR^2)/h(R)]
  → 2 · 1 = 2.
```

## 2. Compact range

`F` is continuous and positive on `[2,∞)` (note 34).  Therefore

```
G_C(R) := F(C R^2)/F(R)
```

is continuous and positive on `[2,∞)`, and on every compact interval
`[2,U]` it has a finite maximum.

## 3. Global bound

Choose `U` so large that `G_C(R) ≤ 3` for `R ≥ U` (possible by §1).
On `[2,U]`, `G_C` is continuous, hence bounded by some `M_C`.  Set

```
C_2(C) := max(1, 3, M_C) < ∞.
```

Then (Q) holds for all `R ≥ 2`.

The same argument gives, for every fixed `K ≥ 1`,

```
F(C R^K) ≤ C_K(C) F(R),        C_K(C) < ∞,
```

with `C_K(C) ≥ 1` (the asymptotic ratio is `K`).

## 4. Consequence for the conditional theorem

If the **quadratic radical hypothesis**

```
(H1_2)   R_bc^+ = rad(a(a+z)) ≤ C R^2
```

holds, then, using monotonicity of `F` (note 34) and (Q),

```
F(R_bc^+) ≤ F(C R^2) ≤ C_2(C) F(R).
```

So the proof of note 30 goes through with `H1_2` in place of the
linear `H1`.  The constants change (`C_1` becomes `C_2(C)`), but no
new number-theoretic input is needed.

Analogously, for `n=5,z=0` the quadratic auxiliary hypothesis

```
(H1_0_2)   rad(H(H±1)) ≤ C R^2
```

suffices for the same reduction.

## 5. Status

- Linear `H1`/`H1_0` are **false**: Evertse's `S`-unit theorem makes
  the ratios unbounded (note 42).
- Quadratic `H1_2`/`H1_0_2` are **open**.  The certified record is
  `Q=R_bc/R²≥4335.13` at `(a,b)=(300,180)` (note 42), and the older
  `793.36` at `(18,13)` is only a secondary record; `K` can exceed `2`.
  A finite `Q` does not refute the existential constant `C`; one needs
  `Q` **unbounded**.
- The scans up to `a,b≤60` stayed at `Q≈793`, but the 91-digit
  `(300,180)` tuple breaks that plateau.  The data are consistent with
  slow growth; they are **not** evidence for a bounded `Q`.
- So the quadratic route is **not refuted**; it requires
  `Q` bounded, or a proof of H1_2/H1_0_2.  If a family with unbounded
  `Q` is found, the quadratic route dies.
- If `H1_2` or `H1_0_2` holds, the corresponding conditional theorem
  survives.

This is the correct weakening of the radical route.

## 6. Lean status

`lean/FourTermABC/QuadraticComparison.lean` formalizes
`F(C R²) ≤ C₂(C)F(R)` with the explicit crude constant

```
C₂(C) = 100 + log(max(C³, C·C0²))/log 2.
```

It uses `F u ≤ log u` and the elementary bound `g(3t) ≤ 100 g(t)` for
`t ≥ e^e`, so no compactness/asymptotic argument is needed.  This is a
formalized weaker-constant version of the paper comparison; the exact
paper constant is not claimed.  `ConditionalN5Quadratic.lean` wraps it
as `conditional_n5_log_quadratic` for `R' = C R²`; H1_2 itself remains
a hypothesis.
