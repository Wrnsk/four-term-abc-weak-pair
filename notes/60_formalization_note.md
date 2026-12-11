# Formalizing a four-term abc weakening and a conditional five-term reduction

Draft, 2026-12-11.  Companion to `paper/main.pdf` and the Lean
development in `lean/`.

## Abstract

We describe a Lean 4 formalization of two results around the
`abcd`/`n`-term abc problem.  First, we formalize the unconditional
four-term subexponential bound of Pasten--Sepulveda-Manso (their
Theorem 1.6), in a slightly generalized form that allows an extra
`(log_2^* H)^alpha` factor and a budgeted denominator `D(H)`.
Second, we formalize the reduction of the H-off nonzero-small-pair
part of the five-term case to a uniform quadratic radical estimate
`H1_2`; the `z=0` part reduces to `H1_0_2`.  The formalization
covers the divided triple, the Pasten--Sepulveda triple, the
application of the external Theorem 2.2, absorption, and the final
`log H <= exp(C F(R))` step.  It does **not** prove `H1_2`, the
small-pair hypothesis, or the full five-term assembly; these remain
explicit inputs.  The development builds with Lean 4.37.0-rc1 and the
pinned Mathlib revision, has no `sorry`, and uses exactly one axiom:
the external Theorem 2.2.

## 1. Introduction

The `abcd` conjecture is the four-variable case of the Browkin--
Brzezinski `n`-term abc conjecture: for pairwise coprime nonzero
integers `x_1,...,x_4` with `x_1+...+x_4=0`, one expects
`max |x_j|` to be bounded by a power of `rad(x_1 x_2 x_3 x_4)`.

Pasten and Sepulveda-Manso prove an unconditional subexponential
bound under a small-pair hypothesis.  Their Theorem 1.6 says: if
some pair sum is at most
`H / exp((log H)^tau log_2^* H)`, then
`log H <= exp(tau^{-1} kappa (log_3^* R / log_2^* R) log R)`,
where `R = rad(x_1 x_2 x_3 x_4)`.

The present project formalizes:

1. this four-term bound in a generalized `(alpha,D)` form, with the
   small-pair threshold
   `H / exp((log H)^tau (log_2^* H)^alpha / D(H))`
   and the budget `log D(H) = o(log log H)`;
2. the reduction of the H-off nonzero-small-pair part of the
   five-term case to a uniform quadratic radical estimate `H1_2`
   (the `z=0` part needs `H1_0_2`), including the PSM triple and the
   absorption argument.

The first is a formalized parameter check of the PSM argument; it is
not a new Diophantine input.  The second is a conditional reduction:
`H1_2` is open; the linear `H1` is false; the quadratic `H1_2` is not
refuted.

## 2. The four-term theorem

The Lean declaration is

```
FourTermABC.main_bound_uniform_alpha_D
```

Its statement, in prose:

> There is `C > 0` such that for all pairwise coprime nonzero
> integers `x_1,...,x_4` with `x_1+...+x_4=0`, `H=max|x_j|>=2`,
> if some pair sum satisfies
> `|x_i+x_j| <= H / exp((log H)^tau (log_2^* H)^alpha / D(H))`,
> then `log H <= exp(C F(R))`, where
> `F(R) = (log_3^* R / log_2^* R) log R` and
> `R = rad(x_1 x_2 x_3 x_4)`.

The proof follows the PSM argument: reduce to a pairwise coprime
triple `a+b=c`, apply the external Theorem 2.2, absorb the
`o(1)`/`o(log log H)` factors, and compare `F(R_bc)` with `F(R)`.

The formalization includes the auxiliary estimates needed for the
absorption (`Absorption.lean`, `Budget.lean`, `UniformAlphaD.lean`)
and the `F` comparisons (`Comparison.lean`,
`QuadraticComparison.lean`).

## 3. The conditional five-term reduction

For `n=5`, write the tuple as `x_1,...,x_5` and let `H=max|x_j|`.
If `H` is off a nonzero small pair, relabel so that the three-term
side contains `a` with `|a|=H`, let `b` be the sum of the other two
terms on that side, and let `s=-(a+b)` be the small-pair sum.  Then

```
a+b+s=0,   |s| <= T(H),   d=gcd(a,s),
a=aq*d, b=bq*d, s=sq*d.
```

The divided triple `(aq,bq,sq)` is pairwise coprime.  The PSM triple
is `(|sq|, min(|aq|,|bq|), max(|aq|,|bq|))`; its radical is
`rad(aq*bq)`, since `min*max = |aq|*|bq|`.  Applying Theorem 2.2
gives

```
log(c'/z') / log_2^*(c') <= exp(kappa F(rad(aq*bq))),
```

where `c'` is the largest divided term and `z'` the smallest.  The
small-pair bound yields `exp(E) <= c'/z'`, and the `eta`-absorption
step converts this into

```
log H <= exp(C F(R)),
```

for the ambient radical `R`.

The Lean file `N5HOff.lean` formalizes this chain:

- `HOffData` and `ofTerms` (constructs `d=gcd(a,s)` and the divided
  triple);
- `ofTuple` (labels `a=x_0`, `b=x_1+x_2`, `s=x_3+x_4` and derives
  `b<0`, `|b|<=2H`, `|s|<=|b|` from `|s|<H` and `2|s|<=H`);
- pairwise coprimality of `(aq,bq,sq)`;
- `z'=|sq|`, `H/d <= c' <= 2H/d`;
- the PSM triple `(psmA,psmB,psmC)` and
  `psmA+psmB=psmC`;
- direct application of `theorem_2_2` (`psm_bound'`);
- absorption (`absorption`, `absorption_R`) and power-form
  absorption (`logH_bound_of_power`, `hoff_final_alphaD`);
- the H1_2-type quadratic interface (`absorption_R_quadratic`,
  `hoff_final_alphaD_quadratic`), which uses
  `F(C R^2) <= C_2(C) F(R)`.

## 4. What is not formalized

The following are explicit inputs, not theorems of the development:

1. **H1_2**: `rad(aq*bq) <= C R^2` for an ambient tuple radical `R`.
   The linear form `rad(aq*bq) <= R` is also available as a stronger
   interface, but it is not the paper's hypothesis.
2. **H1_0_2**: the `z=0` analogue; the `z=0` case is not closed.
3. **Small-pair hypothesis**:
   `|s| <= H / exp(EalphaD tau alpha D H)`.  In the `alpha=1/2`,
   `D=1` case this is exactly the PSM small-pair condition.
4. **Size facts for the concrete tuple labeling**: `|s|<H` and
   `2|s|<=H` are still inputs of `ofTuple`.
5. **Thresholds**: `D(H) <= (log H)^(tau-eta)` and
   `log_2^* H + 1 <= (log H)^(eta/2)` are inputs of the
   `EalphaD` wrapper.  They are eventual/elementary, not proved in
   the H-off module.  The wrapper also takes `0 < log H` and
   `1 <= log(log H)` explicitly; both follow from `H >= e^e`, but the
   current interface passes them as parameters.

The development is therefore **not** a proof of the full conditional
five-term theorem, and certainly not a proof of abc.  It is a
verified reduction with explicit interfaces.

## 5. Trust and reproducibility

- Lean 4.37.0-rc1, pinned Mathlib revision.
- `cd lean && lake build`: **6743 jobs**, no `sorry`.
- The only axiom is `FourTermABC.theorem_2_2`
  (`Theorem22.lean`), the external PSM Theorem 2.2.  All other
  declarations depend only on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- The paper source is `paper/main.tex`; the PDF is 9 pages.
- The release tag is `v1.7.0`; see `RELEASE.md`.

## 6. Relation to the literature

The four-term result is PSM Theorem 1.6; the `(alpha,D)` form is a
parameter generalization, not a new proof idea.  The five-term
reduction is the contribution of this project, conditional on
`H1_2`.  The linear `H1` is false (Evertse); the quadratic `H1_2` is
open, with numerical records `Q=R_bc/R^2 >= 4335.13`.  A proof of
`H1_2` would be a research-level uniform radical result; the present
note does not attempt it.

The exponent `2` in `H1_2` is not essential.  For every fixed
`A >= 1`,
```
F(C R^A) / F(R) -> A,
```
so `H1_A : rad <= C R^A` suffices, with a constant depending on `A`.
The method only breaks when `log R_bc / log R` is unbounded; the
weakest radical input of this method is therefore a polynomial bound
of some degree, not specifically the quadratic one.

## References

1. H. Pasten, R. Sepulveda-Manso, *On the abc and the abcd
   conjectures*, arXiv:2406.05083; Bull. Braz. Math. Soc. 56 (2025).
2. Project repository, `Wrnsk/four-term-abc-weak-pair`, tag `v1.7.0`.
3. Lean 4 and Mathlib.
