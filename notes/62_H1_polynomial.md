# H1_2 is not special: any fixed polynomial radical bound suffices

Date: 2026-12-11.  Status: observation / hypothesis weakening, not a
proof of the radical bound.

## 1. The observation

The conditional `n=5` theorem uses the quadratic radical estimate

```
(H1_2)   R_bc <= C R^2,        R = rad(x_1 ... x_n).
```

But the only analytic property of `R^2` used downstream is the
`F`-comparison

```
F(C R^2) <= C_2(C) F(R),       F(u) = (log_3^* u / log_2^* u) log u.
```

The exponent `2` is not essential.  For any fixed `A >= 1` one has

```
F(C R^A) <= C_A(C) F(R)        (R >= 2),
```

with a constant depending on `A` and `C`, but not on `R`.  Indeed,
`log(C R^A) = log C + A log R`, and
`log_3^* u / log_2^* u -> 0` as `u -> infinity`; hence

```
F(C R^A) / F(R)
  = (log(C R^A)/log R) * (h(C R^A)/h(R))  ->  A,
```

where `h(u)=log_3^*u/log_2^*u`.  On the compact range
`2 <= R <= R_0` the ratio is bounded by continuity and positivity of
`F`.  This is the same argument as the quadratic comparison, with
`A` in place of `2`.

## 2. Weakened hypothesis

Define, for a fixed `A >= 1`,

```
(H1_A)   R_bc <= C R^A.
```

Then the entire conditional `n=5` argument goes through with `H1_A`
in place of `H1_2`, and gives

```
log H <= exp(C_A F(R)),
```

where `C_A` depends on `A`, the constants in `H1_A`, and the PSM
constant, but not on the tuple.

In particular:

- `H1_1` is the linear estimate, which is **false** (Evertse).
- `H1_2` is the current quadratic choice.
- `H1_A` for `A > 2` is **strictly weaker** than `H1_2` (for `R >= 1`),
  and still sufficient.
- Any fixed polynomial bound `R_bc <= C R^A` suffices; the degree is
  irrelevant for the qualitative conclusion.

Thus the paper's quadratic exponent is a convenience, not the true
threshold.  The real dichotomy is:

```
linear (false)   vs.   polynomial (open, sufficient).
```

## 3. What this does and does not do

It **does not** prove any radical bound.  `H1_A` for `A > 2` is still
an open uniform radical estimate, and may also be false.  It does,
however, make the conditional theorem more robust: the hypothesis can
be weakened from a fixed quadratic bound to an arbitrary fixed
polynomial bound, with only the final constant changing.

This also clarifies the H1_2 wall: the issue is not the exponent `2`
itself, but whether `R_bc` is polynomially bounded in `R` at all.
A polynomial bound of any degree is enough for
`log H <= exp(C F(R))`.

## 4. Formalization status

Lean currently has the quadratic comparison only:

```
FourTermABC.F_quadratic_comparison :
  F (C * R^2) <= C2 C * F R.
```

A general `F_power_comparison` for `F(C R^A)` would require a new
compact-range argument and a new constant `C_A(C)`.  The interface
would then be `H1_A` (`rad <= C R^A`) in place of `H1_2`.

This is a bounded formalization project, but it does not change the
mathematical status: the radical bound remains an input.

## 5. Subexponential factors and the endpoint

The fixed-power hypothesis can be weakened further.  If

```
R_bc <= C R^A exp(o(log R)),
```

then `log R_bc = A log R + o(log R)`, so
`F(R_bc)/F(R) -> A`, and the same conclusion follows.  More generally,
the method only needs

```
log R_bc = O(log R),
```

i.e. a polynomial bound of some degree.  This is the endpoint: if
`log R_bc / log R` is unbounded, the `F`-comparison no longer gives a
constant multiple of `F(R)`, and the absorption step fails.

Thus the weakest radical hypothesis of this method is

```
(H1_poly)   R_bc is polynomially bounded in R,
```

not the quadratic `H1_2`.

## 6. Recommendation

- Paper-level: state the conditional theorem with a general
  polynomial exponent `A`, or at least remark that `A=2` is arbitrary.
- Lean-level: only worth doing if the paper is revised; otherwise the
  existing quadratic interface is sufficient.
- Do not expect this to prove H1_A; it only weakens the hypothesis.
