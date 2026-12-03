# Status after the `n = 5` formalization and review cycles

This note records the state of the project after the Lean work on
`notes/19–22` and the hostile reviews.  It is a status report, not a new
mathematical result.

## 1. What is formalized

Lean 4.37.0-rc1, `lake build` succeeds with **6671 jobs**, no `sorry`.

- The full four-term chain (`notes/04`): reduction, radical interface,
  `log_k^*`, the Theorem 2.2 axiom, Steps 3–4, absorption, Step 5,
  comparison, `main_bound` `(★)`, Corollary 2, and the uniform,
  `D`-general, `α`-general and `(α,D)`-general variants.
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

The intended conditional `n = 5` theorem with `R'' ≤ C₀ R` is **not**
stated in Lean.  Three inputs are missing:

1. the compactness comparison
   `F(C₀ R) ≤ C₁(C₀) F(R)`;
2. the transfer from `|z| ≤ H^{1-η}` to `(W)` for the triple
   (requires a threshold `H ≥ H₀` or an explicit hypothesis);
3. the link `H ≤ c*d` and `d ≤ H^{1-η}` from the `maxAbs5`/`N5Triple`
   data.  `ConditionalN5.lean` takes both as explicit hypotheses; the
   arithmetic lemma deriving them from `c = max(...)` is not proved.

`conditional_n5_log_compare` makes the `C₀` comparison and `(W)`
explicit hypotheses; it does not prove them.  The only unproved Lean
**axiom** is `theorem_2_2`; the three inputs above are unproved
hypotheses, not axioms.

Numerically, up to `10^7` family A has `R''/R ≤ 6.877` and family B
has `≤ 5.196`, but these are not the records.  The smooth-successor
search for family A finds `6.877` (`S≤17`), `17.356` (`S≤23`), and
`58.289` (`S≤29`, `a≤10^14`; adding `31`/`37` or `N=10^15` does not
increase it):

```
a = 84 397 424 534 527,
H = 168 794 849 069 057,
R''/R = 58.289255932... .
```

A targeted family-B search (`S≤53`, `a≤10^12`, 12 036 382 smooth `a`,
72 hits; `S≤47`, `a≤10^13` gives 57 hits, no larger) finds a larger
value:

```
a = 7 263 025 = 2695^2,
H = 14 526 053,
R''/R = 153.374004856... .
```

Both family-B records are squares (`x=265, 2695`) with `x^2+2` smooth;
a square search over `x≤10^8` (282 397 smooth `x`, 7 hits) finds no
larger value.  This is a sparse Ramanujan–Nagell-type structure; for
`S={2,3,17,41}` the complete list of `x^2+2` S-smooth up to `10^16`
has 14 solutions, with `x=2695` the largest (note 25).  Fixed-`S`
finiteness gives a constant `C(S)`, but no uniform `C`; this is the
precise missing input (note 26).  Note 27 records the structural
auxiliary-sum barrier: no regrouping into an abc equation avoids the
new radical or the loss of `H`.  Note 28 gives a positive
subcase reduction for `|J|=4`: if a pair containing `H` has small sum
`s`, the triple `(s,-a,-b)` is pairwise coprime and Theorem 2.2
applies with auxiliary radical `R·rad(s)`.  The parity issue for the
full quadruple is irrelevant for this case.

So the earlier constant conjecture `R''/R ≤ 4573/665` is **false**,
and any common constant would have to be at least `153.374`.  The
weaker `R'' ≤ R^{1+o(1)}` is **not** refuted: the family-A `58.289`
example has exponent `≈1.066`, and the family-B `153.374` example has
`≈1.185`; both are compatible with `o(1)`.  Whether `R'' ≤ C R` holds
for some larger constant, or whether the ratio is unbounded, is open.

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
  (1 962 689 prime powers, 6 hits, max `6.877`).

## 4. Honest assessment

- The zero-sum triple, the division by `d`, and the radical divisibility
  of the `n = 5` reduction are formalized.
- The remaining gaps are:
  - the `C₀` comparison is a compactness statement about `F`;
  - the `(W)` transfer needs `exp((log c)^τ sqrt(log_2^* c)) ≤ H^η`,
    which holds only for large `H` (or under an extra hypothesis);
  - the link `H ≤ c*d`, `d ≤ H^{1-η}` from the max data is not proved.
- The first two gaps are analytic; the third is arithmetic/combinatorial.
  None is a missing case split, and none is just Lean engineering.
- No claim is made that the five-term abc conjecture or the full
  conditional `n`-term theorem is proved.

## 5. Possible next steps

1. Prove `F(C₀R) ≤ C₁(C₀)F(R)` in Lean (compactness; technical).
2. Prove the `(W)` transfer with an explicit threshold `H₀`.
3. Stop the Lean line at the current honest interfaces and return to
   the mathematics (the `S`-unit/radical estimates of notes 17/19/20).
