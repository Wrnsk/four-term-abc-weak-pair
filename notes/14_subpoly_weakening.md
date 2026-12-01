# A subpolynomial weakening of the pair condition

This note extends the weakening of note 08 (and the negative-`α` discussion
of note 12).  The factor `log_2^* H` in the pair condition can be replaced
by an essentially arbitrary factor `D(H)` that is subpolynomial in
`log H`, i.e. `log D(H) = o(log log H)`.  The conclusion
`log H ≪_ε rad(x₁x₂x₃x₄)^ε` is unchanged.

## 1. Statement

Let `x₁, x₂, x₃, x₄` be nonzero integers with

```
x₁ + x₂ + x₃ + x₄ = 0,
```

pairwise coprime, and put

```
H = max_i |x_i|,        R = rad(x₁ x₂ x₃ x₄).
```

Let `τ > 0`, `α ∈ ℝ` (fixed), and let `D : [2,∞) → [1,∞)` satisfy

```
log D(u) = o(log log u)     (u → ∞).                     (14.1)
```

Assume the weakened pair condition

```
|x_i + x_j|  ≤  H / exp( (log H)^τ · (log_2^* H)^α / D(H) )   (W_D)
```

for some pair `i < j`.  Then

```
log H  ≪_ε  R^ε        for every ε > 0.                   (14.2)
```

The constant depends on `ε, τ, α, κ` and on the function `D` (through the
threshold where (14.1) starts to dominate), but not on the quadruple.

## 2. Proof

The proof is the chain of note 04 with one extra term in Step 3.

Let `a = |x_i + x_j|`, `c = H`, and `R' = rad(bc)` as in the reduction of
note 04 (after relabelling, `a + b = c`).  Assumption `(W_D)` gives

```
a  ≤  c / exp( E / D(c) ),      E := (log c)^τ (log_2^* c)^α.
```

Hence

```
E / D(c)  ≤  log(c/a).                                   (14.3)
```

Dividing (14.3) by `log_2^* c` and applying Theorem 2.2 (the abc input,
used as in note 04) gives

```
(log c)^τ (log_2^* c)^{α-1} / D(c)
    ≤  log(c/a) / log_2^* c
    ≤  exp( κ F(R') ),                                   (14.4)
```

where

```
F(u) = (log_3^* u / log_2^* u) · log u.
```

Taking logarithms of (14.4):

```
τ log log c + (α - 1) log_3^* c - log D(c)  ≤  κ F(R').  (14.5)
```

For fixed `α`, `(α - 1) log_3^* c = o(log log c)` (note 04, Step 4).
Together with (14.1),

```
(α - 1) log_3^* c + log D(c)  =  o(log log c).           (14.6)
```

Choose `C_δ` so that for `c ≥ C_δ`

```
(α - 1) log_3^* c + log D(c)  ≤  (τ/2) log log c.        (14.7)
```

Then (14.5) gives

```
(τ/2) log log c  ≤  κ F(R')     (c ≥ C_δ).               (14.8)
```

The comparison `F(R') ≤ C₁ F(R)` of note 04 (Step 5) yields

```
log log c  ≤  (2κC₁/τ) F(R)     (c ≥ C_δ).               (14.9)
```

Exponentiating,

```
log c  ≤  exp( C F(R) ),      C = 2κC₁/τ.                (14.10)
```

For `2 ≤ c < C_δ`, `F(R) ≥ log 2` (note 04, Step 5), so increasing `C` if
necessary absorbs the finitely many small values.  Thus

```
log H  ≤  exp( C F(R) )
```

for a constant `C = C(τ, α, D, κ)`.  Corollary 2 of note 04 now gives
(14.2).  ∎

### 2.1 A stronger budget form

The proof only uses that `τ log log c - log D(c)` grows like `η log log c`
for some `η > 0`.  Indeed, if

```
∃ η > 0,   log D(u) ≤ (τ - η) log log u     (u → ∞),      (14.11)
```

then (14.5) gives

```
η log log c + (α - 1) log_3^* c  ≤  κ F(R'),
```

and since `(α - 1) log_3^* c = o(log log c)`, we get
`(η/2) log log c ≤ κ F(R')` for large `c`.  The rest is unchanged.  Thus:

- (14.11) implies (14.2);
- (14.1) is the special case where one may take any `η < τ`;
- `D(u) = (log u)^δ` with `δ < τ` satisfies (14.11) with `η = τ - δ`.

This is the clean "budget" interpretation: the term `τ log log c` is the
total budget, `D` may consume up to `τ - η`, and `η` is what remains for
the absorption of `log_3^* c` and for the bound on `F`.

## 3. Examples

### 3.1 Iterated logarithms

For fixed `m ≥ 3` and `β_k ≥ 0`,

```
D(u) = ∏_{k=3}^m (log_k^* u)^{β_k}
```

satisfies (14.1), because

```
log D(u) = ∑_{k=3}^m β_k log log_k^* u = o(log log u).
```

So the pair condition can be weakened by dividing the exponent by any fixed
product of powers of iterated logarithms.

### 3.2 A much larger factor

For `0 ≤ γ < 1`,

```
D(u) = exp( (log log u)^γ )
```

satisfies (14.1).  The resulting condition is

```
|x_i + x_j|  ≤  H / exp( (log H)^τ (log_2^* H)^α / exp((log log H)^γ) ).
```

This is far weaker than the paper's hypothesis: `exp((log log H)^γ)` is
larger than any fixed power of `log_2^* H` for large `H`, so the exponent
is much smaller.  It is still non-vacuous, since

```
exp((log log H)^γ) = (log H)^{o(1)},
```

so `(log H)^τ / exp((log log H)^γ) → ∞`.

### 3.3 The general slogan

The proof only uses the budget condition (14.11).  A clean special case is
`log D(u) = o(log log u)`, i.e. `D` is **subpolynomial in `log H`**:

```
D(H) = (log H)^{o(1)}.
```

In this sense the factor `log_2^* H` of the paper is not essential at all;
any subpolynomial factor can stand in its place.  The budget form (14.11)
is weaker still: it also allows `D(H) = (log H)^{τ - η}` for any `η > 0`.

## 4. The polynomial boundary

If `D(u) = (log u)^δ` with `δ > 0`, then

```
log D(u) = δ log log u,
```

which is not `o(log log u)`.  The loss in (14.6) becomes

```
(α - 1) log_3^* c + δ log log c,
```

so the coefficient of `log log c` in (14.5) is `τ - δ`.  Thus:

- `D(u) = (log u)^δ` with `δ < τ` works (take `η = τ - δ` in (14.11));
- `δ ≥ τ` is not covered by this argument.

This is the same kind of trade-off as in note 12: the larger the factor
`D`, the more of the budget `τ log log c` it consumes.  The extremal
polynomial is `D(u) = (log u)^{τ - η}`; at `δ = τ` the budget is exhausted
and the argument gives no bound on `log log c`.

### 4.1 The boundary `δ = τ`

At `δ = τ`, `D(u) = (log u)^τ` and the condition becomes

```
|x_i + x_j|  ≤  H / exp( (log_2^* H)^α ).
```

The budget inequality is `τ log log c - log D(c) = 0`, so (14.5) reduces to

```
(α - 1) log_3^* c  ≤  κ F(R').
```

For `α < 1` the left-hand side is negative, so this gives **no lower bound**
on `F(R')`; for `α > 1` it gives an upper bound on `F`, which is useless
for bounding `log log c` from above.  Thus the method gives no bound at
`δ = τ`.

This is a **methodological** boundary, not a counterexample to the
conclusion: the condition at `δ = τ` may still imply the subexponential
bound, but the present argument does not see it.

## 5. Relation to the previous notes

- Note 08 is the case `D ≡ 1`, `α ∈ [0,1]`.
- Note 12's negative `α` is the case `D(u) = (log_2^* u)^{-α}`, a fixed
  power of `log_2^* u`.
- The present note allows any `D` satisfying the budget condition (14.11),
  in particular any `D` with `log D = o(log log)`.  This includes factors
  far larger than any fixed power of `log_2^* u` (e.g.
  `exp((log log u)^γ)`), products of iterated-log powers, and the
  polynomial `D(u) = (log u)^δ` with `δ < τ`.
- The statement is formulated for any fixed `α`.  For `α > 1` the
  hypothesis is stronger than the paper's, so the interesting range is
  `α ≤ 1`; for `α < 0` this composes with note 12.
- The barrier of note 12 (uniformity in `α` would give an unconditional
  abcd bound) is not affected: the constant here depends on `D` (through
  the threshold `C_δ`), and the argument does not give a uniform-in-`D`
  version.

## 6. Lean formalization

The analytic `D`-chain is now formalized in Lean:

- `step3_div_D` and `step4_log_of_step3_D` in `Analytic.lean`
  (note 14, equations (14.3)–(14.5));
- `step4_log_budget` in `Budget.lean` (the budget step
  `τ log log c − log D(c) ≥ η log log c` plus the absorption of
  `(1/2) log_3^* c`).

The full `D`-general theorem is now formalized in
`lean/FourTermABC/UniformD.lean`:

- `main_bound_uniform_D` — `(★)` for `(W_D)` with a uniform `C`;
- `corollary2_uniform_D` — `log H ≪_ε rad^ε` for `(W_D)`, uniform in the
  quadruple.

The pen-and-paper proof above is complete, and its Lean counterpart is
checked (modulo the single axiom `theorem_2_2`).
