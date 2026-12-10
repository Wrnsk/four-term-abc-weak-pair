# Project WD: the `(W)` scale with a `D` factor

## 1. Goal

For `0<τ<1`, `0≤α≤1`, and a positive differentiable `D`, study

\[
  G(u)=\frac{u}{\exp E(u)},\qquad
  E(u)=\frac{(\log u)^\tau(\log_2^*u)^\alpha}{D(u)}.
\]

For `D=1`, `α=1/2` this is the proved `(W)` monotonicity.  The
question is which regularity of `D` makes `G` eventually increasing.

## 2. Assumptions

On `u≥U0`:

1. `D(u)≥1`;
2. `D` is differentiable;
3. there is `C_D<τ` with
   \[
     \left|\frac{uD'(u)}{D(u)}\right|\le \frac{C_D}{\log u}.
   \]
   The inequality `C_D<τ` makes `E` increasing, which is needed for
   the n=5 transfer.

Assumption 3 is a slow-variation condition.  The size budget
`logD=o(loglog)` alone is **not** enough: `D` may oscillate and `G`
jumps.

## 3. Derivative computation

Put `L=\log u`, `S=\log L=\log_2^*u` for large `u`.  Then

\[
  \log E=\tau\log L+\alpha\log S-\log D,
\]
hence
\[
  \frac{E'}{E}
  =\frac{\tau}{uL}+\frac{\alpha}{uLS}-\frac{D'}{D}.
\]
Therefore
\[
  uE'(u)
  =E(u)\left(\frac{\tau}{L}+\frac{\alpha}{LS}
    -\frac{uD'}{D}\right).
\]
Using assumptions 1 and 3,
\[
  |uE'(u)|
  \le E(u)\left(\frac{\tau+\alpha+C_D}{L}\right)
  =\frac{L^{\tau-1}S^\alpha}{D(u)}(\tau+\alpha+C_D)
  \le (\tau+\alpha+C_D)L^{\tau-1}S^\alpha.
\]
Since `τ−1<0`, `L^{\tau-1}S^\alpha→0`; hence `uE'(u)→0`.
In particular, for all sufficiently large `u`,
\[
  uE'(u)\le \frac12.
\]

## 4. Monotonicity

Since
\[
  G'=\exp(-E)(1-uE'),
\]
the bound `uE'≤1/2` gives `G'>0`.  Thus `G` is strictly increasing
for all sufficiently large `u`.

## 5. What this buys

This is exactly the missing `(W)`-transfer for the α,D triple bound:
one can replace `Wscale τ` in the `n=5` assembly by `G_{α,D}`, at the
cost of the slow-variation hypothesis 3.  The paper's `D`-budget alone
does not suffice.

## 6. The n=5 transfer

The same argument as for `Wscale` gives the transfer.  Suppose
`G=G_{α,D}` is increasing on `[C,∞)`, and positive integers
`a,c,g,H,z` satisfy

\[
  ag\le z\le \frac{H}{\exp E(H)},\qquad H\le cg,\qquad C\le H/g.
\]

Put `Z=z/g` and `X=H/g`.  Then `a≤Z`, `X|H`, and

\[
  Z\le \frac{X}{\exp E(H)}
  \le \frac{X}{\exp E(X)}
\]

because `E(X)≤E(H)` for large `H` (here `C_D<τ` is used).  Since
`G` is increasing and
`X≤c`,

\[
  a\le Z\le G(X)\le G(c)=\frac{c}{\exp E(c)}.
\]

Thus the weak-pair hypothesis transfers to the `(α,D)` scale, exactly
as in the `D=1`, `α=1/2` case.

## 7. Lean status

The monotonicity theorem is now formalized in
`lean/FourTermABC/N5WD.lean`:

```
exists_Galphad_monotoneOn_of_slow :
  (0<τ<1) → (0≤α≤1) → 0≤C_D<τ →
  D≥1 eventually →
  |uD'/D|≤C_D/log u eventually →
  D differentiable eventually →
  ∃U, C0≤U ∧ MonotoneOn (GalphaD τ α D) (Ici U).
```

The proof combines `hasDerivAt_GalphaD`, the pointwise scalar bound,
the two asymptotic limits, and `strictMonoOn_of_deriv_pos`.

The companion `exists_EalphaD_monotoneOn_of_slow` proves eventual
monotonicity of `EalphaD` itself; the tuple wrapper
`conditional_n5_tuple_alpha_D` consumes the triple and pair assemblies.
The remaining work is packaging the two thresholds into a final
`_of_le` statement.

## 8. Final Lean statement

`conditional_n5_final_alpha_D` (in `N5TupleAlphaD.lean`) is the
end-to-end α,D statement.  Given `WDSlow τ α C_D D`, `0<η<τ`, a
uniform positive `D` and the size budget on `[C0,∞)`, it produces

```
∃ C₀ Cfinal, 1 ≤ C₀ ∧ 0 < Cfinal ∧
  ∀ R R' tuple H,
    2≤R → 2≤R' → R'≤C₀R² → ...
    → log H ≤ exp(Cfinal F(R)).
```

The proof obtains `Ctriple` from
`conditional_triple_bound_uniform_alpha_D`, chooses `C₀` from
`GmonoK`/`EmonoK`, derives the `F` comparison from `R'≤C₀R²`, and
calls the tuple wrapper.  Build: 6743 jobs, no `sorry`.

**Scope caveat.**  The five-term hypotheses (`sum`, `PairwiseCoprime5`,
`maxAbs5`, `z=x₀+x₁+x₂`) are inert, and `R` is a free parameter, not
`rad(x₀x₁x₂x₃x₄)`.  The theorem is therefore the divided-pair core of
the `H`-off-pair case, not the full five-term reduction; the latter
remains the paper-level assumption documented in Section 7.

## 9. Next steps

1. Formalize the derivative computation for `G` in Lean.
2. Formalize `uE'→0` from the slow-variation bound.
3. Prove `MonotoneOn G (Ici U)`.
4. Replace `Wscale` in `N5Uniform`/`N5UniformTuple` by `G_{α,D}`.
5. State the final n=5 α,D theorem under hypothesis 3.
