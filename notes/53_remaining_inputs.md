# Remaining inputs: ledger

This note lists every input still used by the paper and the Lean
development, with its status.  It is meant to prevent mixing published
theorems, paper-proved lemmas, explicit hypotheses, and open
conjectures.

## 1. Published input

**PSM Theorem 2.2** (Pasten--Sepulveda-Manso, arXiv:2406.05083).
For pairwise coprime positive `a+b=c`,
\[
  \frac{\log(c/a)}{\log_2^* c}
  \le \exp\bigl(\kappa F(\rad(bc))\bigr),
  \qquad
  F(u)=\frac{\log_3^* u}{\log_2^* u}\log u.
\]
Status: published, derived there from Matveev.  In Lean it is the only
axiom, `theorem_2_2`.  This is not an open problem of this project.

## 2. Paper-proved input

**Monotonicity of `(W)`** (note 49).
For `0<τ<1`, `G(u)=u/exp((log u)^τ sqrt(log_2^* u))` is strictly
increasing for `u≥C_τ`, and the weak-pair transfer holds under the
extra threshold `C_τ≤H/g`.  Status: proved on paper with explicit
constants, and now **formalized** in `N5WScalar`: the scalar limit
`u*WexpDeriv τ u→0` gives eventual monotonicity, with explicit
noncomputable threshold `WmonoK τ`.  The final theorem uses
`WmonoK τ≤C₀` instead of assuming `MonotoneOn`.

## 3. Open input: H1_2

After the reduction to a triple,
\[
  \mathrm{H1_2:}\qquad R_{bc}^+=\rad(ab)\le C R^2.
\]
Status: **open**, and likely false.  On the extremal family
`(1,1,H,-2^a,-3^b)` it becomes the URC-type bound
\[
  \rad(2^a+3^b)\le C\,\rad(2^a+3^b-2).
\]
Linear H1 is false by Evertse; quadratic H1_2 is not known.  Numerical
record: `Q≥4335.13` at `(a,b)=(300,180)`.  This is the main wall of the
`n=5` theorem.

## 4. Thresholds and finite exceptions

The paper theorem is stated for `H` above an explicit threshold; the
finitely many smaller `H` are absorbed into `C'`.  In Lean the
corresponding hypotheses are explicit:
\[
  C_0\le \exp(\Wexp τ H),\qquad
  C0\le \exp(\Wexp τ H),\qquad
  1\le \frac{H}{\exp(\Wexp τ H)}.
\]
They are not new mathematics; they place `H` in the range where the
monotonicity and `T(H)≥1` arguments apply.

## 5. Open case: `z=0`, `n=5`

If the small pair has zero sum, the reduction to H1_2 does not apply.
The case reduces to another URC-type estimate
\[
  \rad(H+1)\le C\rad(H)
\]
on the family `H=2^a+3^b`; see note 50.  Status: open, and not softer
than H1_2.

## 6. Open case: no small pair / `n≥6`

Without a small pair, the reduction to a triple is unavailable.  For
`n≥6` the zero-pair case descends to the no-small-pair core (note 33),
which is abc-hard.  Status: open.

## 7. H-on-pair case

If `H` lies on the small pair, the complement is used as the pair and
the argument reduces to a smaller instance (note 06).  This case is not
part of the uniform Lean statement, which assumes `H` off the pair
(`z=x₀+x₁+x₂`, `H=|x₀|`).

## 8. Lean statement gaps

The uniform Lean theorem
`N5UniformTuple.conditional_n5_tuple_uniform_rad` has:

- a uniform constant `Cfinal`, quantified before `R` and the tuple;
- `R=rad(x₀x₁x₂x₃x₄)`;
- the two-factor radical `rad(x₀(z-x₀))≤R'`;
- `MonotoneOn (Wscale τ)` and the thresholds as explicit hypotheses;
- only the `H`-off-pair, `z≠0` case.

Remaining formal gaps:

1. The exact equality `R'=C₀R²` has been replaced by the abstract
   `F`-comparison in the main declaration and by the inequality
   `R'≤C₀R²` in
   `conditional_n5_tuple_uniform_rad_of_le`; the `F` comparison is
   derived internally.  The paper's inequality
   is now represented without forcing `C₀R²` to be a natural.
2. The five-term sum, coprimality, and max hypotheses are not used in
   the proof; the Lean statement is effectively a divided-triple
   theorem.
3. `H`-on-pair and `z=0` are not formalized.
4. ~~The monotonicity of `Wscale` is assumed.~~ Formalized in
   `N5WScalar`; the final theorem uses the explicit threshold
   `WmonoK τ≤C₀`.
5. The Lean covers the `(W)` case `α=1/2`, `D=1`, not general `α,D`.

## 9. What is *not* an input

- abc itself is not assumed.
- No unproved statement about squarefree values is assumed.
- No unproved URC statement is assumed; H1_2 is an explicit hypothesis,
  not a theorem.
- `theorem_2_2` is the only Lean axiom.
