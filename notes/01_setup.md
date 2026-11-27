# 01. Setup and conventions

## 1. Radical

For a non-zero integer `n`, `rad(n)` is the largest positive squarefree divisor
of `n`. Equivalently, `rad(n) = ∏_{p | n} p`.

## 2. Iterated logarithms

For `t > 0`, put `log_1 t := log t` (natural logarithm), and
`log_k t := log(log_{k-1} t)` whenever this is defined and positive.

**Truncation convention** (same as in Pasten–Sepúlveda-Manso): for `k ≥ 1`,

    log_k^*(t)  :=  max( log_k(t), 1 ),

with the convention `log_k(t) := −∞` when `log_k(t)` is undefined
(i.e. when some inner iterated logarithm is `≤ 0`). In particular,
`log_k^* t ≥ 1` for all `t > 0`, and `log_k^* t = log_k t` for all
sufficiently large `t`.

**Equivalent piecewise form.** The same convention can be written as

    log_k^*(t)  =  log_k(t)    if  log_k(t) ≥ 1,
    log_k^*(t)  =  1           otherwise (or if log_k(t) is undefined).

In this form, each `log_k^*` is manifestly continuous and `≥ 1` on `(0, ∞)`.
We use this form in Step 5(i) of `notes/04_four_term_weakened.md` to obtain
continuity of `F` without checking each truncation threshold by hand.

## 3. Pairwise coprime quadruples

A quadruple of non-zero integers `(x_1, x_2, x_3, x_4)` is **admissible** if

- `gcd(x_i, x_j) = 1` for all `i ≠ j` (pairwise coprime),
- `x_1 + x_2 + x_3 + x_4 = 0`.

For an admissible quadruple, put

    H  :=  max_j |x_j|,        R  :=  rad(x_1 x_2 x_3 x_4).

Because the `x_j` are pairwise coprime, the products `x_1 x_2` and `x_3 x_4`
have disjoint prime support, and therefore

    R  =  rad(x_1 x_2) · rad(x_3 x_4).

Consequently, for any two indices `i < j`,

    rad(x_i x_j)  |  R,       hence       rad(x_i x_j)  ≤  R.

This is used in Step 1 of `notes/04_four_term_weakened.md` (Case A and Case B)
to deduce `R' = rad(bc) ≤ R`.

## 4. What is not assumed

- No ordering condition on `|x_1|, ..., |x_4|` beyond `H = max_j |x_j|`.
- No restriction on signs: each `x_j` can be positive or negative, as long as
  the sum is zero and pairwise coprimality holds.
- No lower bound on `|x_j|` beyond coprimality: `x_j = ±1` is allowed.

## 5. References

- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083.
- H. Pasten, *The largest prime factor of n² + 1 and improvements on
  subexponential ABC*, Invent. Math. 236 (2024), 373–385.
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear
  form in logarithms of algebraic numbers. II*, Izv. Math. 64 (2000),
  1217–1269.
