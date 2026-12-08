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
3. there is `C_D` with
   \[
     \left|\frac{uD'(u)}{D(u)}\right|\le \frac{C_D}{\log u}.
   \]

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

## 6. Next steps

1. Formalize the derivative computation for `G` in Lean.
2. Formalize `uE'→0` from the slow-variation bound.
3. Prove `MonotoneOn G (Ici U)`.
4. Replace `Wscale` in `N5Uniform`/`N5UniformTuple` by `G_{α,D}`.
5. State the final n=5 α,D theorem under hypothesis 3.
