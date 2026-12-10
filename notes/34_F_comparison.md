# The `F`-comparison is unconditional

The earlier **linear** form of the conditional theorem assumed

```
(H2)   F(C R) ≤ C_1(C) F(R)        (R ≥ 2),
F(u) = (log_3^* u / log_2^* u) · log u.
```

This note proves (H2) for every `C ≥ 1`; it is a compactness
statement, not a number-theoretic hypothesis.  The current theorem
uses the quadratic comparison `F(C R²) ≤ C_2(C)F(R)` from note 39.

## 1. Definitions

For `u ≥ 2` let

```
log_2^* u = max( log log u, 1 ),
log_3^* u = max( log log log u, 1 ),
F(u) = (log_3^* u / log_2^* u) · log u.
```

Here `log_k u = −∞` when the iterated logarithm is undefined, and
`log_k^* = max(log_k u,1)`, as in note 04 §1.  With this convention all
three functions are continuous on `[2,∞)`, and `F(u) > 0`.

## 1.1 Monotonicity

**Lemma.**  `F` is nondecreasing on `[2,∞)`.

**Proof.**  Split at the truncation points.

- `2 ≤ u ≤ e^e`: both `log_2^*` and `log_3^*` equal `1`, so
  `F(u)=log u`, increasing.
- `e^e ≤ u ≤ e^{e^e}`: `log_3^*=1`, and with `t=log log u ∈ [1,e]`,
  `F(u)=log u / t = e^t/t`; its derivative in `t` is
  `e^t(t−1)/t^2 ≥ 0`.
- `u ≥ e^{e^e}`: with `t=log u ≥ e^e`, `log_2 u=log t`,
  `log_3 u=log log t`, so
  `F(u)= t·log log t / log t`.  Put `s=log t ≥ e`; then
  `F=e^s·log s/s`, whose derivative in `s` is
  `e^s( log s·(s−1)+1 )/s^2 > 0`.

The pieces match continuously at `e^e` and `e^{e^e}`; hence `F` is
nondecreasing.  ∎

## 2. Lemma

**Lemma.**  For every `C ≥ 1` there is `C_1(C) ≥ 1` such that

```
F(C u) ≤ C_1(C) F(u)        for all u ≥ 2.                    (34.1)
```

**Proof.**  Fix `C ≥ 1`.  First choose `U_0` large enough:
`U_0 ≥ max(C, e^{e^e}, U_1(C))`, where `U_1(C)` is a threshold making
(34.3) hold for `u ≥ U_1(C)`.

*Compact range.*  On the fixed interval `[2,U_0]` the function
`u ↦ F(Cu)/F(u)` is continuous and positive (the denominator is
positive), hence bounded by some `K = K(C,U_0)`.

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

Indeed,

```
log_3(Cu) − log_3(u)
 = log( log_2(Cu)/log_2(u) )  →  0,
```

because `log_2(Cu)/log_2(u) → 1`.  For `u ≥ U_0 ≥ e^{e^e}` the
iterated logs are untruncated, so for `u ≥ U_1(C)` the difference is
at most `1`.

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
- the **quadratic** hypothesis (H1_2) `R_bc^+ ≤ C R²` (note 39).

The linear (H1) is **false** (note 42); it is not the hypothesis used
in note 30.  The `F`-comparison itself is no longer a gap.

## 4. Remarks

- The constant `C_1(C)` is not explicit; it comes from a compactness
  bound on `[2,U_0]`.  This is enough for the conditional theorem,
  which only needs existence.  The comparison is formalized in
  `FourTermABC/Comparison.lean` (and the quadratic version in
  `QuadraticComparison.lean`); the legacy interface
  `conditional_n5_log_compare` still takes it as a hypothesis, while
  `main_bound_uniform` uses the proved version.
- The same argument applies to any fixed number `k` of iterated
  logarithms: one proves `log_k^*(Cu) ≤ log_k^*(u)+1` eventually by
  induction from `log_{k-1}(Cu)/log_{k-1}(u) → 1`; `C_1` then depends
  on `k` and `C`.
- The lemma is **not** the statement `F(CR)=F(R)+O(1)`; it is the
  weaker comparison needed in note 30.  The difference matters near
  truncation points, where the compactness argument is used.
