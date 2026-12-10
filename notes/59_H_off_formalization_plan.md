# Formalizing the paper's H-off reduction

## Why this is not a wrapper

The existing Lean α,D core is a **divided pair** `(z,x₀)` with
`z=x₀+x₁+x₂`.  The paper's H-off reduction uses a different pair:

```
a = term of size H on the three-term side,
b = sum of the other two terms on that side,
s = -(a+b) = small-pair sum,
a+b+s = 0.
```

So a new module is needed; the current `conditional_n5_final_alpha_D`
cannot be reused directly.

## Combinatorial Step 1: the divided triple

From the five-term tuple with `H` off the small pair:

1. relabel so that `a = x₀`, `|a| = H`, and the small pair is
   `(x₃,x₄)`;
2. set `b = x₁+x₂`, `s = -(x₃+x₄) = x₀+x₁+x₂`;
3. prove `a+b+s=0` and `|s| ≤ T(H)`;
4. `d = gcd(a,s)` divides `b` because `b=-(a+s)`;
5. define `a'=a/d`, `b'=b/d`, `s'=s/d`;
6. prove `a'+b'+s'=0` and pairwise coprimality of `a',b',s'`;
7. `c'=max(|a'|,|b'|,|s'|)`, `z'=min(...)`; show `z'=|s'|`,
   `c'≥H/d`, `c'≤2H/d`, `|z'|≤|s|/d`.

## Analytic Step 2: PSM on `(a',b',s')`

Apply the external Theorem 2.2 to the two non-small terms:

```
log(c'/|z'|)/log₂*c' ≤ exp(κ F(R_bc)),  R_bc=rad(a'b').
```

Then:
```
R_bc = rad(aq*bq)   (the two large divided terms),
|s| ≤ T(H),  d ≤ |s|,
```
and the absorption argument gives
```
log H ≤ exp(C₀ F(R_bc)).
```
Do **not** replace `R_bc` by the tuple radical here: the linear
divisibility `rad(aq*bq)∣R` is stronger than H1_2 and is not the
paper's input.  Only H1_2 gives the quadratic comparison
`R_bc≤C R²`, used in Step 3 below.

## Final Step 3: H1_2 and F comparison

H1_2 gives `R_bc ≤ R_bc⁺ ≤ C R²`; monotonicity and quadratic comparison
of `F` give
```
log H ≤ exp(C₀ C₂(C) F(R)).
```

## Lean module plan

New file `N5HOff.lean`:

- `HOffData` structure: tuple, small pair, `a,b,s,d,a',b',s'`;
- combinatorial lemmas:
  - `dvd_b`, `sum_divided`, `pairwise_divided`;
  - `c'_lower`, `z'_eq`, `z'_upper`;
- analytic bridge:
  - `logStar_c'_le_logStar_H`;
  - apply `conditional_triple_bound_uniform_alpha_D` or PSM directly;
- final wrapper producing the paper constant.

This is a multi-session module; the first target is the combinatorial
`HOffData` and `a'+b'+s'=0`, pairwise coprimality, and the `c',z'`
inequalities.

## Lean progress

`N5HOff.lean` now has:

- `HOffData` with `d = Int.gcd a s`;
- `divided_sum : aq+bq+sq=0`;
- `dvd_a/b/s`;
- `isCoprime_aq_sq` via `isCoprime_div_gcd_div_gcd_of_gcd_ne_zero`;
- `bq = -(aq+sq)`, hence `isCoprime_aq_bq`, `isCoprime_bq_sq`.

Next: add `H` and `|a|=H`, then prove `c'≥H/d` and `z'=|sq|`.

Done: `aq*d=H`, `c'≥H/d`, `sq*d=|s|`, `z'=sq` from
`|s|<|a|` and `|s|≤|b|`, and the upper bound `c'≤2H/d` from
`|b|≤2H`.  The combinatorial size bounds are complete.

Done: `logStar c'≤logStar H+1` and the real ratio bound
`exp(E)≤c'/z'` from `|s|≤H/exp(E)`.

Done: PSM on the triple

```
psmA=|sq|, psmB=min(|aq|,|bq|), psmC=max(|aq|,|bq|),
```

with `psmA+psmB=psmC`, pairwise coprimality, `psmC=c'`,
`psmA=z'`, and `psmB*psmC=|aq|*|bq|`.  Direct application of
`theorem_2_2` gives `psm_bound'`, and absorption gives

```
E/(logStar 2 H+1) <= exp(kappa F(rad(aq*bq))).
```

Done: the linear interface `rad(aq*bq)∣R` (hypotheses `hRpos`,
`hR`), the `F_comparison` step with `C1`, and

```
absorption_R :
  E/(logStar 2 H+1) <= exp(C F(R)).
```

Done: the eta-absorption `logH_bound_of_ratio`, and a wrapper through
Step 3 (not the full H-off case):

```
hoff_final_of_small :
  exp(E) <= c'/z',  H>=e^e,  E>=(logH)^eta,
  logStar H+1 <= (logH)^(1-eta),  1/2 < eta
  => exists C>0, logH <= exp(C F(R)).
```

The `eta>1/2` hypothesis is real for this form: with `E` of size
`(logH)^tau`, choosing `eta<=tau` forces `tau>1/2`.  A power form is
also available:

```
logH_bound_of_power :
  0<delta, (logH)^delta <= E/(logStar H+1), E/(logStar H+1)<=exp(CF)
  => logH <= exp((C/delta) F).
```

It avoids `eta>1/2`.  `hoff_final_of_lower_power` derives its lower
bound from `E>=L^eta` and `logStar H+1<=L^(eta/2)`, and
`hoff_final_alphaD` instantiates `E=EalphaD` using
`rpow_eta_le_EalphaD`.  Thus no `eta>1/2` is needed; the remaining
analytic input is the growth bound `logStar H+1<=L^(eta/2)`
(together with `D(H)<=L^(tau-eta)` and smallness).

`HOffData.ofTerms` constructs `d=gcd(a,s)` and the divided triple from
`a,b,s`; `HOffData.ofTuple` labels a five-term tuple as
`a=x₀`, `b=x₁+x₂`, `s=x₃+x₄`.  The gcd/division inputs are no longer
assumptions.  `ofTuple` derives `b<0`, `|b|<=2H`, and `|s|<=|b|`
(from `2|s|<=H`); the remaining inputs are `|s|<H`, `2|s|<=H`, the
smallness bound `|s|<=H/exp(E)` and the eventual `logStar` bound.

`R` has two interfaces.  The linear one is `rad(aq*bq)|R`; the
H1_2-type one is `rad(aq*bq)<=C R^2`, handled by
`absorption_R_quadratic` and `hoff_final_alphaD_quadratic` via
`F_quadratic_comparison`.  Thus the quadratic comparison is in the
file; what remains is choosing the concrete tuple radical `R` and
proving the H1_2 bound.

### PSM sign/ordering layer (done)

`aq>0`, `bq<0`, and

```
max(|aq|,|bq|) = min(|aq|,|bq|) + |sq|,
```

so the PSM triple is `(psmA,psmB,psmC)=(|sq|,min,max)` with
`psmA+psmB=psmC`.  Pairwise coprimality is derived from the divided
triple.
