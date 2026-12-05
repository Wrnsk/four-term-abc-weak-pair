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
C  = max( e^e, exp(L₀) ).
```

Enlarge `C` once more, if necessary, so that `exp(E(C)) ≥ C`;
this is possible because `E(u) → ∞`.  For `u ≥ C`, put
`L = log u ≥ L₀ ≥ e`.  Then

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
a g ≤ z ≤ H / exp(E(H)),        H ≤ c g.
```

Put `X = H/g`.  From `ag ≤ z`,

```
a ≤ z/g ≤ H/(g exp(E(H))) = X / exp(E(H)).
```

Since `g ≤ H/exp(E(H))`, we get `exp(E(H)) ≤ H/g = X`; by the
choice of `C`, `exp(E(H)) ≥ exp(E(C)) ≥ C`, so `X ≥ C`.  Also
`H = Xg ≥ X`, hence `E(H) ≥ E(X)` by monotonicity of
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

- `(W)` is proved on paper for `u ≥ C` with explicit `C`.
- The Lean development keeps `MonotoneOn (Wscale τ) (Ici C)` as an
  explicit hypothesis; the paper proof above closes that gap
  mathematically.
- The theorem is now conditional only on H1_2 (and on the large-`H`
  thresholds that place `H` above `C`).
