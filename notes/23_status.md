# Status after the `n = 5` formalization and review cycles

This note records the state of the project after the Lean work on
`notes/19–22` and the hostile reviews.  It is a status report, not a new
mathematical result.

## 1. What is formalized

Lean 4.37.0-rc1, `lake build` succeeds with **6675 jobs**, no `sorry`.

- The full four-term chain (`notes/04`): reduction, radical interface,
  `log_k^*`, the Theorem 2.2 axiom, Steps 3–4, absorption, Step 5,
  comparison, `main_bound` `(★)`, Corollary 2, and the uniform,
  `D`-general, `α`-general and `(α,D)`-general variants.
- `QuadraticComparison.lean`: `F(C R²) ≤ C₂(C)F(R)` with a crude
  explicit constant, formalizing the paper comparison of note 39.
- `ConditionalN5Quadratic.lean`: the H1_2 wrapper
  `conditional_n5_log_quadratic` (`R' = C R²`), using the quadratic
  comparison; H1_2 itself remains a hypothesis.
- `ConditionalSingleton.lean`: an abstract `(W)`-transfer.  For a
  pairwise coprime triple `a + b = c` with `(W)` and
  `rad(b*c) ≤ R` (or `rad(a*b*c) ≤ R`), it proves
  `log c ≤ exp(C F R)`.  This is **not** note 20's power-saving lemma.
- `N5Basic.lean`: `PairwiseCoprime5`, `maxAbs5` and basic lemmas.
- `N5Triple.lean`: the zero-sum triple, the division by `d = gcd(z,x_1)`
  with pairwise coprimality, and the radical divisibility
  `rad(a*b*c) ∣ rad(z*x_1*(z-x_1))`, including a version with
  `Nat.Coprime a b`, `Nat.Coprime a c`, `Nat.Coprime b c` and
  `c = max(...)`.
- `ConditionalN5.lean`: the Step-5 log return
  (`H ≤ c*d`, `d ≤ H^{1-η}`), and `conditional_n5_log_compare`, which
  takes an explicit `R'` with `rad(a*b*c) ≤ R'` and the comparison
  `F R' ≤ c1 * F R` (arbitrary `c1 > 0`) as a hypothesis.

## 2. What is not formalized

The intended conditional `n = 5` theorem with `R_bc ≤ C₀ R²` is
**not** stated in Lean.  (The Lean interfaces use the stronger upper
bound `rad(a*b*c) ≤ R'`.)  Three inputs are missing:

1. the compactness comparison `F(C₀ R²) ≤ C₂(C₀) F(R)`: proved on
   paper in note 39, but not yet formalized; the Lean interface
   `conditional_n5_log_compare` still takes it as a hypothesis;
2. the transfer from `|z| ≤ H^{1-η}` to `(W)` for the triple
   (requires a threshold `H ≥ H₀` or an explicit hypothesis);
3. the link `H ≤ c*d` and `d ≤ H^{1-η}` from the `maxAbs5`/`N5Triple`
   data.  `ConditionalN5.lean` takes both as explicit hypotheses; the
   arithmetic lemma deriving them from `c = max(...)` is not proved.

`conditional_n5_log_compare` makes the `C₀` comparison and `(W)`
explicit hypotheses; it does not prove them.  The comparison is proved
on paper (note 34) but not formalized; `(W)` and the arithmetic link
are the remaining unproved inputs.  The only unproved Lean **axiom**
is `theorem_2_2`; these are hypotheses, not axioms.

Theorem 2.2 uses the radical `rad(bc)`, not `rad(abc)`.  In the
prime-family small-singleton triple the correct radical is
`R_bc = rad(H(H-2))`; the earlier notes used
`R'' = rad(z·H·(H-2)) ≤ rad(z)·R_bc`, which is an upper bound.  In the
prime family `z=2`, this doubled all family-A ratios.  The corrected
family-A values are `3.438` (`S≤17`), `8.678` (`S≤23`), and `29.145`
(`S≤29`, `a≤10^14`; adding `31`/`37` or `N=10^15` does not increase
it):

```
a = 84 397 424 534 527,
H = 168 794 849 069 057,
R_bc/R = 29.145... .
```

Family B has `z=-1`, so `R_bc=R''` and its values are unchanged.
Note 18's family is defined for **every** `H≡5 (mod 12)`, not only
prime `H`; the ratio formula does not use primality.  A targeted search
without an `H`-prime filter (`S≤47`, `a≥2`, `a≤10^13`, 140 hits;
57 with `H` prime) finds

```
a = 7 263 025 = 2695^2,
H = 14 526 053,
R_bc/R = 153.374004856...,
```

with second `19.694` at `a=9 447 152 317` (composite `H`).  A separate
run (`S≤53`, `a≥2`, `a≤10^12`) has 72 prime-`H` hits and the same
record.
Both family-B records are squares (`x=265, 2695`) with `x^2+2` smooth;
the valid square search restricts to `x≡±1 mod6` and gives 15 hits
(without an `H`-prime filter), maximum `x=2695`, second `5.196` at
`x=265`; the `H`-prime subset is `x=1,5,7,23,265,2695`.  For
`S={2,3,17,41}` the list of `x^2+2` S-smooth up to `10^16` has 14
solutions, but it only controls `y`, not `x`; it does not by itself
explain the `153.374` family-B record (note 25).  Fixed-`S` finiteness
gives `C(S)`, not a uniform `C` (note 26).

Note 27's earlier "no regrouping keeps `H`" claim was **false**: the
`2+2+1` regrouping keeps `H` and gives the theorem radical
`R_bc=rad(H(H-z))`; for `H=17`, `R_bc=255≤R=714`.  The obstruction is
the quadratic estimate `R_bc≤C R²` (H1_2), not the loss of `H`; the
linear form only has a large lower bound.  Note 28
gives a positive subcase reduction for `|J|=4`: if a pair containing
`H` has small sum, the theorem applies with radical `R_bc=rad(ab)≤R`,
so no extra radical input is needed.  If no such pair exists, the
triple `(z,a,-(a+z))` still has the small term `z` and reduces the
case to the same **quadratic** estimate
`R_bc=rad(a(a+z))≤C R²` (H1_2, note 39); the linear form is not
refuted, but only has the lower bound `3.7·10^8` (note 37).  The huge
ratios in note 36 are artifacts of the wrong partition.  Note 29 generalizes this to every `n≥5`
**with a nonzero small pair sum**, both orientations: let `L` be the
side containing `a` (`|a|=H`), `M` the other side, `z=Σ_M ≠ 0`, and
`w=Σ(L\{a})=-(a+z)`; after dividing by `gcd(z,a)` the triple is
pairwise coprime and the theorem radical is `rad(a(a+z))`.  Thus
there is no separate `|J|` case in this regime; only the radical
estimate remains (`|J|=2` and `|J|=4` small-pair subcases are
stronger).  The **zero** small-pair case `z=0` is not closed for
`n=5`: the naive Theorem 2.2 application to the remaining triple
bounds only `c/a`; the auxiliary estimate H1_0
(`rad(H(H±1))≤CR`) is **not refuted** (note 38 gives the lower bound
`1.86·10^8`), so the case is open (note 32).  For
`n≥6`, note 33 shows that `z=0` with no other nonzero small pair is
a **one-way descent** to a subproblem of the open no-small-pair core,
not a new phenomenon and not an equivalence.
Note 30 states a conditional `n≥5` theorem for the nonzero-small-pair
regime with the **quadratic** hypothesis H1_2.  The linear H1 is
**not refuted** (note 37): the valid family `(1,1,H,-2^a,-3^b)` gives
`rad(2^a+3^b)/6`, reaching `3.7·10^8` (a lower bound); but `Q=R_bc/R²` is only
`≈793`, so a finite constant may cover it.  H1_2 is not refuted and is
sufficient (note 39); `K` can exceed `2`, but that alone does not
refute an existential `C`.
Note 31 is the consolidated summary (conditional theorem, unconditional
cases, records, Lean status).

The earlier constant conjecture `R_abc/R ≤ 4573/665` is **false**;
in the correct normalization the family-A record is `29.145`, and the
note-24 ratio has record `153.374`.  Linear H1 and H1_0 are **not
refuted**: notes 37/38 give only the lower bounds `3.7·10^8` and
`1.86·10^8`.  Quadratic H1_2/H1_0_2 are **open** and sufficient.  The radical route survives in quadratic
form; the no-small-pair / full abc-type input is the alternative.

## 3. Review history

- Notes 17/18 were reviewed twice.  The first review found a false
  minimum-pair bound `H−3` (correct is `(H+1)/2`), an overclaimed
  S-unit interpretation, and a false disjoint-pairs coprimality claim.
  All were fixed.
- Note 20 was reviewed three times.  The final version has the
  nondegeneracy assumptions, the `log_2^*` denominator, the
  `F(CR)` compactness comparison, and no claim that the Lean theorem
  is literally its lemma.
- Notes 19–22 were reviewed twice.  The second review found residual
  overclaims (`R·H^{o(1)}` as a sufficient condition, “analytic core”,
  “only unproved input”, the `C₀` assembly, and the `x₂+x₃` citation);
  these were fixed in `d474e1b`.
- Note 24 and the three search scripts were reviewed twice.  The first
  review found the false `gcd(z,a)=1` WLOG, the family-B/`10^15`
  conflation, the incomplete prime-power domain, and the fixed-`C1`
  comparison interface; these were fixed in `8898a72` and `ae7d17b`.
  The final pass confirmed the arithmetic and the script counts
  (1 962 689 prime powers, 6 hits, max `3.438` in the corrected
  normalization).
- A later adversarial review (2026-12-03) found: (i) a systematic
  `rad(abc)` vs `rad(bc)` confusion, inflating family A by `rad(z)`;
  (ii) note 27's "no regrouping keeps `H`" was false (the `2+2+1`
  regrouping keeps `H`); (iii) note 28's small-pair reduction is
  stronger than stated (`R_bc≤R`, no `F(CR)`); (iv) several
  factorizations in notes 19/25 were radical lists, not full
  factorizations; (v) the square search mixed valid and invalid
  (even `x`) family-B tuples.  These are corrected.
- A second post-fix review (2026-12-03) found: (i) family B is defined
  for all `H≡5 mod12`, so the `H`-prime filter was unjustified (removed;
  square search 15 hits, smooth search 140 hits, max `153.374`, second
  `19.694`); (ii) note 27's block triple need not be pairwise coprime
  (division by `d=gcd(z,x_1)` added); (iii) note 20's smallest-term
  identification needs `H≥2^{1/η}` (small `H` compact); (iv) note 28
  dropped the `log_2^*` factor; (v) count provenance (`140/57` vs
  `72/178`).  Fixes in `2a87647` and `3f62d1e`.
- A third review (2026-12-03) found note 32's `n=5,z=0` step vacuous:
  Theorem 2.2 bounds `c/a`, not `c`, so the balanced remaining triple
  gives no `H` bound.  The case reduces to the auxiliary estimate
  `rad(H(H±1))≤CR` (H1_0), which is **not refuted**; note 38 gives only
  the lower bound `1.86·10^8`, and quadratic H1_0_2 is open.  The case
  is open.
  Note 33's descent is a one-way descent to a subproblem of the
  no-small-pair core, not an equivalence or a solution.  The
  universal-triple data point is `C≥306.7479`.  Corrected in
  `cd347d6` and subsequent commits.
- A direct search (note 35) initially appeared to refute H1_0, but the
  family `(1,-1,2^k+1,-1,-2^k)` has the nonzero small pair
  `(2^k+1,-2^k)` containing `H`; the reduction uses that pair and gives
  ratio `1`.  The large `rad(2^k+2)/2` is an artifact of the wrong
  partition.  H1_0 is **not refuted**: note 38 gives only the lower
  bound `1.86·10^8`, and H1_0_2 is open.
- The same applies to note 36: the family
  `(1,1,2^m,-1,-(2^m+1))` has the small pair
  `(2^m,-(2^m+1))` containing `H`, so its huge ratio is an artifact.
- Note 37 gives a **valid** H1 lower-bound example:
  `(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, with `H` off every small pair.
  The ratio is `rad(2^a+3^b)/6`, reaching `3.7·10^8` at
  `a=30,b=19`.  This is a lower bound, not a refutation; quadratic
  H1_2 is open (`Q=R_bc/R²≈793`; `K` can exceed `2`, but a finite `Q`
  does not refute an existential constant).
- Note 38 gives a **valid** H1_0 lower-bound example:
  `(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`, with only the zero pair and `H`
  off all pairs.  The ratio is `rad(2^a+3^b+1)/6`, reaching
  `1.86·10^8` at `a=30,b=19`.  Linear H1_0 is not refuted; quadratic
  H1_0_2 is open (`Q≈23.4`; `K` can exceed `2`).
- Note 39 proves `F(CR^2)≤C_2(C)F(R)`; this is what makes H1_2/H1_0_2
  sufficient.  The radical route survives in quadratic form.

## 4. Honest assessment

- The zero-sum triple, the division by `d`, and the radical divisibility
  of the `n = 5` reduction are formalized.
- The remaining gaps are:
  - the `C₀` comparison is proved on paper (note 34), but not yet
    formalized in Lean;
  - the `(W)` transfer needs `exp((log c)^τ sqrt(log_2^* c)) ≤ H^η`,
    which holds only for large `H` (or under an extra hypothesis);
  - the link `H ≤ c*d`, `d ≤ H^{1-η}` from the max data is not proved.
- The `(W)` gap is analytic; the third is arithmetic/combinatorial.
  None is a missing case split, and none is just Lean engineering.
- Beyond Lean, linear H1/H1_0 are **not refuted**: notes 37/38 give
  only the lower bounds `3.7·10^8`/`1.86·10^8`.  `Q=R_bc/R²` reaches
  only `≈793` (H1) and `≈23` (H1_0); a finite `Q` does not refute an
  existential constant, so the **quadratic** H1_2/H1_0_2 remain open
  and sufficient (note 39).  The radical route survives in quadratic
  form; the no-small-pair / full abc-type input is the alternative.
- No claim is made that the five-term abc conjecture or the full
  conditional `n`-term theorem is proved.

## 5. Possible next steps

1. Formalize `F(C₀R²) ≤ C₂(C₀)F(R)` in Lean (paper proof note 39;
   technical).
2. Prove the `(W)` transfer with an explicit threshold `H₀`.
3. Prove the quadratic H1_2/H1_0_2 (notes 30/39), or find a family
   with **unbounded `Q=R_bc/R²`** to refute them.  The linear versions
   are not refuted; they only have lower bounds (notes 37/38).  The
   no-small-pair / full abc-type input is the alternative.
