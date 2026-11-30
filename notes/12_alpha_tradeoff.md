# 12. Negative α: compact-uniformity and the constant trade-off

**Status:** draft / informal note. Extends note 08. Not formalized in Lean.
**Depends on:** `notes/08_general_alpha.md` (proof technique), Theorem 2.2
of Pasten–Sepúlveda-Manso.

---

## 1. Uniform version on a compact α-interval

Note 08 proves Lemma 1_α for each fixed `α ∈ [0,1]`, with a constant
`C(τ,α,κ)`.  The same proof actually works for negative `α`, uniformly on
compact intervals.

**Lemma 2_A.** Fix `A > 0` and `τ > 0`.  There is a constant
`C = C(A, τ, κ) > 0` such that Lemma 1_α holds, with this same `C`, for
every `α ∈ [−A, 1]`.

*Proof.*  For `α = 1`, note 08 gives
`log log c ≤ (κ/τ) F(R')` and hence the conclusion with
`C_1^{(1)} := max(κ C_1/τ, (log log C_0)/c_0)`.

For `α < 1`, note 08 uses the absorption inequality

```
(1−α) · log_3^* c  ≤  (τ/2) · log log c        (c ≥ C_δ(τ,α)).
```

If `α ≥ −A`, then `1−α ≤ 1+A`.  Choose `C_δ = C_δ(τ,A) ≥ C_0` such that

```
(1+A) · log_3^* c  ≤  (τ/2) · log log c        (c ≥ C_δ);
```

this is possible because `log_3^* c = o(log log c)`.  Then the same
inequality holds for every `α ∈ [−A, 1)`, and the rest of the proof of note
08 goes through verbatim, giving

```
log c  ≤  exp( (2κ C_1 / τ) · F(R) )
```

for `c ≥ C_δ`, and the finite range `2 ≤ c < C_δ` is absorbed into

```
C_2^{(A)} := max( 2κ C_1 / τ ,  (log log C_δ)/c_0 ).
```

Taking `C := max(C_1^{(1)}, C_2^{(A)})` proves the claim.  ∎

So negative `α` is not a problem *per se*: for each fixed `α < 0` the lemma
holds, and on every compact `α`-interval the constant is uniform.

---

## 2. Why the constant cannot be uniform as α → −∞

The threshold in `(W_α)` is

```
T_α(H)  :=  H / exp( (log H)^τ · (log_2^* H)^α ).
```

For fixed `H > e^e`, `log_2^* H > 1`, so `T_α(H) → H` as `α → −∞`.
Since `m < H` always, for every admissible quadruple with `H > e^e` there
is some (very negative) `α` for which `(W_α)` holds: just take `α` so
negative that `T_α(H) ≥ m`, where `m = min_{i<j} |x_i+x_j|`.

The inequality `m < H` is elementary: the three sums
`p = x_1+x_2`, `q = x_1+x_3`, `r = x_1+x_4` satisfy
`p+q+r = 2x_1`, so one of `|p|,|q|,|r|` is at most `2H/3`; hence
`m ≤ 2H/3 < H` for `H > 0`.

Now suppose that Lemma 1_α held with a **single constant `C_0` for all**
`α < 1`.  Then every admissible quadruple with `H > e^e` would satisfy

```
log H  ≤  exp( C_0 · (log_3^* R / log_2^* R) · log R );
```

for `H ≤ e^e` the conclusion is absorbed into a larger absolute constant.
That is an **unconditional subexponential bound for the four-term abc
conjecture**, which is not known.  Therefore a uniform-in-α version cannot
be expected: any proof of it would prove an unconditional abcd bound.

Equivalently: the constant `C(τ,α,κ)` must depend on `α`, and in
applications where `α` is chosen very negative it also depends on `H`.
This is the precise sense in which `α = 0` is the natural endpoint of the
family: it is the weakest hypothesis for which the constant is bounded
independently of `α` (indeed on all of `[0,1]`).

---

## 3. Quantitative trade-off

For a quadruple with `m = min_{i<j} |x_i+x_j|` and `m < H`, the condition
`(W_α)` is equivalent to

```
(log H)^τ · (log_2^* H)^α  ≥  log(H/m).
```

Writing `L := log_2^* H > 1`, this is

```
α  ≤  α_c(H)  :=  ( log log(H/m) − τ · log log H ) / log L .
```

For a pair sum that is a fixed fraction of `H`, say `m = cH` with
`0 < c < 1`, this gives

```
α_c(H)  =  ( log log(1/c) − τ · log log H ) / log log log H
        ≈  − τ · log log H / log log log H  →  −∞ .
```

So covering pair sums proportional to `H` forces `α` to grow negatively
with `H`.  In the proof, the constant grows with `|α|` through
`C_δ(τ,α)`; and by §2, a uniform-in-α constant cannot be expected without
an unconditional bound.  Thus the resulting constant is not uniform in
`H`.

This is not a defect of the proof: by §2, a uniform version would already
give an unconditional abcd bound.  It is the precise trade-off between the
strength of the hypothesis and the size of the constant.

---

## 4. Conclusion

- For each fixed `α < 1`, Lemma 1_α holds; on every compact
  `α`-interval the constant is uniform (Lemma 2_A).
- `α = 0` is the weakest endpoint with a constant independent of `α`: the
  hypothesis is `|x_i+x_j| ≤ H/exp((log H)^τ)`, with no `log_2^*` factor.
- Negative `α` weakens the hypothesis further, but the constant must depend
  on `α`; a uniform-in-α version would imply an unconditional subexponential
  bound for abcd, which is not known.
- A genuinely new idea would be needed to get uniformity in `α`, or to
  prove a matching lower bound showing that the constant must grow.

---

## 5. References

- `notes/08_general_alpha.md` (Lemma 1_α, proof technique).
- `notes/04_four_term_weakened.md` (the `α = 1/2` case).
- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083 (Theorem 2.2).
