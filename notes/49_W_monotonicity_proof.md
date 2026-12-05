# Proof of the `(W)` monotonicity

This note proves on paper the analytic input that was frozen in Lean:
the function

```
G(u) = u / exp(E(u)),      E(u) = (log u)^τ * sqrt(log_2^* u),
```

is strictly increasing for all sufficiently large `u`, `0 < τ < 1`.
Consequently the weak pair condition implies the `(W)` inequality.

## 1. The threshold

Let

```
δ = 1 - τ > 0,
L₀ = max( e, 2^{1/δ}, (8τ/δ)^{2/δ} ),
C  = exp(L₀).
```

For `u ≥ C`, put `L = log u ≥ L₀ ≥ e`.  Then

```
log L ≥ 1,      log_2^* u = log L,
E(u) = L^τ sqrt(log L).
```

## 2. Derivative

For `u ≥ C`,

```
E'(u) = (L^{τ-1}/u) * (τ sqrt(log L) + 1/(2 sqrt(log L))).
```

Indeed, differentiating `L^τ sqrt(log L)` with `L = log u` gives

```
τ L^{τ-1} * (1/u) * sqrt(log L)
  + L^τ * (1/(2 sqrt(log L))) * (1/(L u)),
```

and the second term is `(L^{τ-1}/u)/(2 sqrt(log L))`.

Hence

```
G'(u) = G(u) * (1/u - E'(u))
      = (G(u)/u) * (1 - u E'(u)).
```

So it suffices to prove `u E'(u) < 1`.

## 3. The scalar bound

Since `L ≥ e`, we have `log L ≥ 1`, hence

```
sqrt(log L) ≤ log L,       1/(2 sqrt(log L)) ≤ 1/2.
```

Therefore

```
u E'(u) = L^{τ-1} (τ sqrt(log L) + 1/(2 sqrt(log L)))
        ≤ L^{-δ} (τ log L + 1/2).
```

For `L ≥ 1`, the elementary inequality
`log L ≤ (2/δ) L^{δ/2}` gives

```
L^{-δ} τ log L ≤ (2τ/δ) L^{-δ/2}.
```

By the choice of `L₀`,

```
(2τ/δ) L^{-δ/2} ≤ 1/4,       L^{-δ}/2 ≤ 1/4.
```

Thus

```
u E'(u) ≤ 1/4 + 1/4 = 1/2 < 1.
```

So `G'(u) > 0` for `u ≥ C`, and `G` is strictly increasing on
`[C, ∞)`.

## 4. From the weak pair to `(W)`

Let `a,c,g,H,z` be positive integers with

```
a g ≤ z ≤ H / exp(E(H)),        H ≤ c g,
C ≤ H/g.
```

The last condition is the necessary large-`H` threshold.  Put
`X = H/g`.  From `ag ≤ z`,

```
a ≤ z/g ≤ H/(g exp(E(H))) = X / exp(E(H)).
```

Since `g ≤ H/exp(E(H))`, we get `exp(E(H)) ≤ H/g = X`, so
`X ≥ C` by the assumed threshold.  Also `H = Xg ≥ X`, hence
`E(H) ≥ E(X)` by monotonicity of
`E` on `[C,∞)`.  Therefore

```
a ≤ X / exp(E(H)) ≤ X / exp(E(X)) = G(X).
```

Finally `X = H/g ≤ c` and `G` is increasing, so

```
a ≤ G(X) ≤ G(c) = c / exp(E(c)).
```

This is exactly the `(W)` inequality

```
a ≤ c / exp((log c)^τ * sqrt(log_2^*(c))).
```

## 5. Status

- The monotonicity of `G` is proved on paper for `u ≥ C` with explicit
  `C`.
- The transfer to `(W)` is proved under the additional threshold
  `C ≤ H/g` (equivalently `C ≤ exp(E(H))` when `g ≤ H/exp(E(H))`).
  Without it the implication is false: for example
  `τ=0.9, a=1, c=100, g=1, H=16, z=1` satisfies the pair bounds but
  gives `a=1 > c/exp(E(c))≈0.756`.
- The Lean development keeps `MonotoneOn (Wscale τ) (Ici C)` and
  `C ≤ H/g` as explicit hypotheses; they match the paper statement.
- The conditional theorem is therefore conditional on H1_2 (or its
  stronger three-factor Lean form), `Wscale` monotonicity, and the
  large-`H` threshold `C ≤ H/g`.
