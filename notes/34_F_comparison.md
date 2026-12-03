# The `F`-comparison is unconditional

The conditional theorem of note 30 assumed

```
(H2)   F(C R) ≤ C_1(C) F(R)        (R ≥ 2),
F(u) = (log_3^* u / log_2^* u) · log u.
```

This note proves (H2) for every `C ≥ 1`; it is a compactness
statement, not a number-theoretic hypothesis.

## 1. Definitions

For `u ≥ 2` let

```
log_2^* u = max( log log u, 1 ),
log_3^* u = max( log log log u, 1 ),
F(u) = (log_3^* u / log_2^* u) · log u.
```

All three functions are continuous on `[2,∞)`, and `F(u) > 0`.

## 2. Lemma

**Lemma.**  For every `C ≥ 1` there is `C_1(C) ≥ 1` such that

```
F(C u) ≤ C_1(C) F(u)        for all u ≥ 2.                    (34.1)
```

**Proof.**  Fix `C ≥ 1`.

*Compact range.*  On `[2,U_0]` the function
`u ↦ F(Cu)/F(u)` is continuous and positive (the denominator is
positive), hence bounded by some `K = K(C,U_0)`.  Choose `U_0` large
enough for the estimates below.

*Large range.*  For `u ≥ U_0`:

```
log(Cu)/log u = 1 + log C / log u ≤ 1 + log C / log U_0.      (34.2)
```

Also `log_2^*` is nondecreasing, so
`log_2^*(u)/log_2^*(Cu) ≤ 1`.  For the other iterated logarithm, for
`u` large enough,

```
log_3^*(Cu) ≤ log_3^*(u) + 1.                                 (34.3)
```

(Indeed, `log_3(Cu) = log_3(u) + o(1)`; for `u ≥ U_0` the difference is
at most `1`, and the `max(·,1)` truncation only helps for small `u`,
which is in the compact range.)

Combining,

```
F(Cu)/F(u)
 = [log_3^*(Cu)/log_3^*(u)] · [log_2^*(u)/log_2^*(Cu)]
   · [log(Cu)/log u]
 ≤ (1 + 1/log_3^*(u)) · 1 · (1 + log C / log U_0)
 ≤ 4                                                           (34.4)
```

for `U_0` chosen with `log C / log U_0 ≤ 1`.  Hence

```
C_1(C) := max( K, 4 )
```

works on all of `[2,∞)`.  ∎

## 3. Consequence

Hypothesis (H2) of note 30 is **proved** for the `F` used in the
project.  The conditional theorem of note 30 therefore depends only on

- Theorem 2.2 (the axiom), and
- (H1) `R_bc^+ ≤ C R` (or `≤ R^{1+ε}`).

The `F`-comparison is no longer a gap.

## 4. Remarks

- The constant `C_1(C)` is not explicit; it comes from a compactness
  bound on `[2,U_0]`.  This is enough for the conditional theorem,
  which only needs existence.
- The same argument applies to any fixed number of iterated
  logarithms, with `C_1` depending on the number.
- The lemma is **not** the statement `F(CR)=F(R)+O(1)`; it is the
  weaker comparison needed in note 30.  The difference matters near
  truncation points, where the compactness argument is used.
