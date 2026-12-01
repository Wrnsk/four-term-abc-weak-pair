# The `(α, D)` general condition

This note combines the `α`-weakening of note 08 with the subpolynomial
factor `D` of note 14.  It gives the most general pair condition proved in
this repository.

## 1. Statement

Let `x₁, x₂, x₃, x₄` be nonzero integers with

```
x₁ + x₂ + x₃ + x₄ = 0,
```

pairwise coprime, and put

```
H = max_i |x_i|,        R = rad(x₁ x₂ x₃ x₄).
```

Let `τ > 0`, `α ∈ [0,1]`, `η > 0`, and let `D : [2,∞) → [1,∞)` satisfy

```
∃ η > 0,   log D(u) ≤ (τ - η) log log u     (u → ∞).      (15.1)
```

Assume the pair condition

```
|x_i + x_j|  ≤  H / exp( (log H)^τ · (log_2^* H)^α / D(H) )   (W_{α,D})
```

for some pair `i < j`.  Then

```
log H  ≪_ε  R^ε        for every ε > 0.                   (15.2)
```

The constant depends on `ε, τ, α, η, κ` and on `D`, but not on the
quadruple.

## 2. Proof

The proof is the chain of note 04 with two modifications: the exponent
`(log_2^* c)^α` instead of `sqrt(log_2^* c)`, and the extra factor
`D(c)`.

Let `a = |x_i + x_j|`, `c = H`, and `R' = rad(bc)` as in the reduction of
note 04.  Put

```
E := (log c)^τ (log_2^* c)^α.
```

Assumption `(W_{α,D})` gives `E / D(c) ≤ log(c/a)`.  Dividing by
`log_2^* c` and applying Theorem 2.2:

```
(log c)^τ (log_2^* c)^{α-1} / D(c)
    ≤  log(c/a) / log_2^* c
    ≤  exp( κ F(R') ).                                   (15.3)
```

Taking logarithms:

```
τ log log c + (α - 1) log_3^* c - log D(c)  ≤  κ F(R').  (15.4)
```

By (15.1),

```
τ log log c - log D(c)  ≥  η log log c.                  (15.5)
```

Combining (15.4) and (15.5):

```
η log log c + (α - 1) log_3^* c  ≤  κ F(R').             (15.6)
```

Since `α` is fixed, `(α - 1) log_3^* c = o(log log c)`.  Hence, for `c`
large enough,

```
(α - 1) log_3^* c  ≥  -(η/2) log log c,
```

and (15.6) gives

```
(η/2) log log c  ≤  κ F(R').                             (15.7)
```

The comparison `F(R') ≤ C₁ F(R)` of note 04 (Step 5) yields

```
log log c  ≤  (2κC₁/η) F(R).                             (15.8)
```

Exponentiating,

```
log c  ≤  exp( C F(R) ),      C = 2κC₁/η.                (15.9)
```

For `2 ≤ c < C_δ`, `F(R) ≥ log 2`, so increasing `C` absorbs the small
values.  Thus `log H ≤ exp(C F(R))`, and Corollary 2 of note 04 gives
(15.2).  ∎

## 3. Special cases

- `D ≡ 1`, `α ∈ [0,1]`: note 08.
- `α = 1/2`, `D` as in note 14: the `D`-weakening with the original
  square-root factor.
- `D(u) = (log u)^{τ - η}`: the extremal polynomial factor, with the
  condition

  ```
  |x_i + x_j|  ≤  H / exp( (log H)^η (log_2^* H)^α ).
  ```

- `D(u) = exp((log log u)^γ)`, `γ < 1`: a much larger factor than any
  fixed power of `log_2^* u`.

## 4. The budget boundary

As in note 14, the term `τ log log c` is the total budget.  If `D`
consumes `τ - η`, then `η` remains for the absorption of
`(1 - α) log_3^* c`.  At `η = 0` (i.e. `D(u) = (log u)^τ`) the budget is
exhausted and the argument gives no bound on `log log c`; this is the same
methodological no-go as in note 14, §4.1.

## 5. Lean status

Two of the three axes are formalized:

- `α ∈ [0,1]`, `D ≡ 1`: `lean/FourTermABC/UniformAlpha.lean`
  (`main_bound_uniform_alpha`, `corollary2_uniform_alpha`);
- `α = 1/2`, arbitrary `D` satisfying the budget:
  `lean/FourTermABC/UniformD.lean` (`main_bound_uniform_D`,
  `corollary2_uniform_D`).

The combined `(α, D)` version is formalized in
`lean/FourTermABC/UniformAlphaD.lean`:

- `main_bound_uniform_alpha_D`;
- `corollary2_uniform_alpha_D`.

The analytic pieces are `step3_div_alpha_D`,
`step4_log_of_step3_alpha_D`, and `step4_log_budget_alpha`.  All three
variants (α-only, D-only, α+D) are now checked by Lean, modulo the single
axiom `theorem_2_2`.
