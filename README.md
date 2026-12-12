# four-term-abc-weak-pair

Research notes on **weakened conditions** for the `n`-term abc conjecture,
for `n = 4` and `n ≥ 5`.

**Paper draft:** `paper/main.tex` — PSM's unconditional `n=4` theorem
(Theorem 1.6) in an `(α,D)` parameter extension, the conditional `n=5`
reduction, the `(W)` lemma, the H1_2 wall, the Lean formalization
scope, and open problems.  The `n=4` theorem is PSM's, not a new proof.

**Formalization note:** `paper/formalization_note.pdf` — what the Lean
development proves, what remains an input, and how to reproduce it.

**Project R report:** `paper/project_R_report.pdf` — data on the
squarefull part of `2^a+3^b`, records, scaling, and the Zsigmondy
ceiling; not a proof of `rad(2^a+3^b)≥H^{1-ε}`.

**Release:** `v1.8.0` (paper snapshot `v1.7.0`); see
[`RELEASE.md`](RELEASE.md) for the frozen artifact, reproduction
commands, and exact scope.

**Review guide:** [`CRITIQUE.md`](CRITIQUE.md) — what is claimed, what
is not, and the specific questions worth attacking.

**Postscript (2026-12-13):** public AI-assisted claims about abc are
unverified; the project remains frozen and conditional.  See
[`POSTSCRIPT.md`](POSTSCRIPT.md).

**Companion repository:** the URC_valid radical-ratio dossier is
[`Wrnsk/radical-ratio-2-3`](https://github.com/Wrnsk/radical-ratio-2-3),
tag [`v0.1.5`](https://github.com/Wrnsk/radical-ratio-2-3/tree/v0.1.5).
It records the corrected valid-pair statement, the Evertse linear
failure, abc/Stewart conditional results, the CRT obstruction, and the
`Q≥4335.13` record.

## Final status (2026-12-10)

The paper records the unconditional `n=4` bound of Pasten--Sepúlveda-Manso
(Theorem 1.6) in a generalized `(α,D)` form; this is PSM's theorem,
not a new proof.  It proves the `n=5` reduction conditionally:

- `H` on the small pair: linear, no H1_2;
- `H` off the small pair: conditional on the uniform quadratic H1_2;
- `z=0`: conditional on the auxiliary H1_0_2.

The final paper constant for nonzero pairs is
`C' = C_abs · max(C1, C2(C))`, where `C_abs` is the absorption
constant of §4.

The analytic `(W)` monotonicity is now **formally proved** in Lean
(`N5WScalar`): the scalar limit `u*WexpDeriv τ u→0` gives eventual
`u*WexpDeriv τ u≤1/2`, hence `MonotoneOn (Wscale τ)` beyond the explicit
threshold `WmonoK τ`.

Lean status: `lake build` succeeds (**6743 jobs**), no `sorry`; the
only unproved axiom is `theorem_2_2`.  Main declarations:

- `conditional_n5_tuple_uniform_rad_of_le` — uniform H-off core, uses
  `R'≤C0R²` and `WmonoK τ≤C0`;
- `conditional_n5_h_on_pair_tuple` — five-term H-on wrapper
  (uniform constant);
- `conditional_n5_zero_pair` — reduced z=0 theorem with H1_0_2;
- `conditional_n5_final_alpha_D` — final α,D divided-pair core under
  `WDSlow` (differentiable `D`, `D≥1`, slow variation, size budget).

H-off reduction: `N5HOff.lean` formalizes the paper's divided triple
through Step 3, **conditional on** the linear input
`rad(aq*bq)≤R`:

- `HOffData`, `divided_sum`, pairwise coprimality of `(aq,bq,sq)`;
- `z'=|sq|`, `c'_ge`, `c'_le`, `c'_le_twoH`;
- `max_abs_eq_min_add`, the PSM triple `(psmA,psmB,psmC)`;
- direct application of `theorem_2_2` (`psm_bound'`), absorption
  (`absorption`, `absorption_R`), and the wrappers
  `hoff_final_of_small`, `hoff_final_alphaD`, and
  `hoff_final_alphaD_quadratic`.

Caveats: `HOffData.ofTerms` constructs the gcd and the divided triple
from `a,b,s`; `HOffData.ofTuple` labels a five-term tuple as
`a=x₀`, `b=x₁+x₂`, `s=x₃+x₄`.  It derives `b<0`, `|b|≤2H`, and
`|s|≤|b|`; the remaining size inputs are `|s|<H` and `2|s|≤H`.  Two radical interfaces are available: the linear
`rad(aq*bq)≤R` (via `absorption_R`) and the H1_2-type
`rad(aq*bq)≤C R²` (via `absorption_R_quadratic` and
`hoff_final_alphaD_quadratic`, using
`F_quadratic_comparison`).  The quadratic exponent is not essential:
any fixed polynomial bound `rad(aq*bq)≤C R^A` suffices (`H1_A`), and
the method only needs `log R_bc=O(log R)` (notes 62, 63).
`hoff_final_alphaD` instantiates
`E=EalphaD` and needs only smallness, `D(H)≤(logH)^(τ−η)`, and the
growth bound `logStar H+1≤(logH)^(η/2)`; no `η>1/2` is required.
The H-on constant is uniform but the wrapper is reduced, and the z=0
wrapper is reduced.  The pair-level `conditional_n5_final_alpha_D`
remains a divided-pair core, while the H-off α,D chain is the one
formalized in `N5HOff`.

Open: H1_2 and H1_0_2 (both URC-type; may be false).

## What is this?

Pasten and Sepúlveda-Manso (arXiv:2406.05083) proved the first unconditional
subexponential bound towards the abcd conjecture, under the hypothesis that the
minimal pair sum among `x_1, ..., x_4` is small:

    min_{i<j} |x_i + x_j|  ≤  H / exp( (log H)^τ · log_2^* H ).    (original)

This repository records:

1. A **weakening** of that hypothesis for `n = 4`: the factor `log_2^* H`
   can be replaced by `(log_2^* H)^α` for any `α ∈ [0,1]`, at the cost of a
   larger constant in the final bound. In particular `α = 0` removes the
   factor entirely: `|x_i+x_j| ≤ H / exp((log H)^τ)` suffices
   (`notes/04_four_term_weakened.md`, `notes/08_general_alpha.md`).
   For `α < 0` the lemma still holds for each fixed `α`, but the constant
   depends on `α`; a uniform-in-α version would imply an unconditional
   abcd bound (`notes/12_alpha_tradeoff.md`).
2. A **conditional** subexponential bound for `n = 5`
   (`notes/05_five_term_weak_triple.md`).
3. A **conditional** subexponential bound for all `n ≥ 5` in the `|J|=2` setup with `z≠0`
   (`notes/06_n_term_conditional.md`), which recovers the `n = 5` case and
   generalises it.
4. Numerical experiments probing the remaining case `H` attained on the
   triple side (`computations/`).
5. A **further weakening**: the factor `log_2^* H` can be replaced by any
   factor `D(H)` that is subpolynomial in `log H`
   (`log D(H) = o(log log H)`), e.g. `D(H) = exp((log log H)^γ)` with
   `γ < 1` (`notes/14_subpoly_weakening.md`).
6. The **most general condition** proved here, combining `α` and `D`:
   `|x_i+x_j| ≤ H / exp((log H)^τ (log_2^* H)^α / D(H))`
   (`notes/15_alpha_D.md`).
7. A **no-go** for the remaining `n = 5` case `H` on `I`: the natural
   repartitioning to the pair-side case fails for `τ = 1/2` and
   `H ≥ 11` (general `τ < 1`: `H ≥ H₀(τ)`), with an explicit family and
   also examples in the nontrivial regime `R < H`, including a
   non-smooth example at `τ = 3/4` (`notes/17_H_on_I_obstruction.md`).
8. A **no-go** for the `|J| ≥ 3` recursion: the natural repartitioning
   to `|J| = 2` fails, for each fixed `τ < 1` and all sufficiently large
   `H`, with an infinite family of `n = 6` examples
   (`notes/18_J_ge_3_recursion.md`).
9. A **structural obstruction** for the small-singleton route: the
   natural three-term reduction introduces the radical of `x_1 - z`,
   which can contain new primes not in `R` (`notes/19_small_singleton.md`).
10. A **conditional small-singleton lemma** (historical linear form):
    if `R_bc = rad(x_1·(x_1-z))` satisfies `R_bc ≤ C R`, then
    `log H ≤ exp(C_1 F(R))` (`notes/20_conditional_singleton.md`).  The
    older `R''` is the upper bound `rad(z)·R_bc`; the current theorem
    uses the quadratic `R_bc ≤ C R²` (H1_2, note 39).
11. An **obstruction map** for `n ≥ 5`, consolidating notes 17–20: what
    is proved, what is conditional, and what is missing
    (`notes/21_obstruction_map.md`).
12. A **Lean plan** for the conditional `n = 5` theorem, with a related
    abstract `(W)`-transfer and the `n = 5` definitions already
    formalized (`notes/22_lean_n5_plan.md`).
13. A **status report** after the Lean work and review cycles: what is
    formalized, what is not, and the two remaining analytic inputs
    (`notes/23_status.md`).
14. The `|J| = 3` case reduces to the **same small-singleton barrier**
    as `H`-on-`I`, with the theorem radical `R_bc = rad(a·(z+a))`;
    the old `R'' = rad(z·a·(z+a))` is `≤ rad(z)·R_bc`, an upper bound
    (`notes/24_J_ge_3_reduction.md`).
15. The family-B square records reduce to the **Ramanujan–Nagell-type
    (S-unit) equation** `x²+2 = S-smooth`; a list for
    `S={2,3,17,41}` up to `10^16` is in
    `notes/25_ramanujan_nagell.md`.  This list controls `y` only; a
    family-B tuple also needs `x` S-smooth.
16. **S-unit finiteness**: for fixed `S` there is a bound `C(S)`, but
    no uniform `C` follows; a uniform radical estimate is a sufficient
    deep missing input (`notes/26_sunit_finiteness.md`).
17. The **`2+2+1` regrouping keeps `H`**: it gives the triple
    `(-z, x_1, x_2+x_3)` with theorem radical
    `R_bc = rad(x_1·(x_1-z))`.  The earlier claim that no regrouping
    keeps `H` was false; the obstruction is the quadratic estimate
    `R_bc ≤ C R²` (H1_2, note 39), while the linear form only has a
    lower bound (`notes/27_auxiliary_sum_barrier.md`).
18. For `|J| = 4` with a small pair **containing `H`**, the triple
    `(s,-a,-b)` is pairwise coprime; Theorem 2.2 applies directly with
    radical `R_bc = rad(ab) ≤ R`, so no extra radical input is needed.
    If no such pair exists, the triple `(z,a,-(a+z))` reduces the
    complement to the same quadratic estimate
    `rad(a(a+z))≤C R²` (H1_2, note 39); no combinatorial case remains
    (`notes/28_J4_small_pair.md`).
19. **General `n ≥ 5` reduction (nonzero small pair)**: let `L` be
    the side containing a maximal element `a` (`|a|=H`), `M` the other
    side, `z=Σ_M x_i ≠ 0` (the small pair sum up to sign), and
    `w=Σ(L\{a})=-(a+z)`.  Then `z+a+w=0`; after dividing by
    `d=gcd(z,a)` the triple is pairwise coprime and the theorem radical
    is `R_bc=rad(a(a+z))`.  Thus every `n≥5` tuple with a nonzero
    small pair sum reduces to the same radical estimate H1, which is
    **false** (note 42, Evertse).  Note 36's huge ratio is a
    wrong-partition artifact.  There is no separate `|J|` case in this
    regime (`notes/29_general_J_reduction.md`).  The `z=0` case is not
    covered by this reduction; for `n=5` linear H1_0 is **false**
    (note 42), and quadratic H1_0_2 is open, so the
    case is open (note 32), and for `n≥6` it descends to a subproblem
    of the open no-small-pair core (note 33).
    The `|J|=2` small-pair subcase is stronger (note 06).
20. **Conditional `n ≥ 5` theorem (nonzero small pair)**: assuming
    Theorem 2.2 and the **quadratic** radical estimate `R_bc^+≤C R^2`,
    the weakened `abcd` condition holds for every `n≥5` tuple with a
    nonzero small pair sum (`notes/30_conditional_n_ge_5.md`,
    `notes/39_F_quadratic_comparison.md`).  Linear H1 is **false**
    (note 42).  The quadratic H1_2 is open and not refuted: the
    certified record is `Q≥4335.13` at `(a,b)=(300,180)` (note 42),
    and a finite `Q` does not refute an existential constant.
    The case `H` off the small pair is formalized modulo H1_2 and the
    `Wscale` monotonicity input
    (`N5Tuple.conditional_n5_tuple_per_instance`).
21. A **main-theorem summary** collecting the conditional `n≥5`
    theorem, the unconditional cases, the numerical records and the
    Lean status (`notes/31_main_theorem_summary.md`).
22. The **`n=5` zero-pair case** is **not** closed by Theorem 2.2
    alone: the remaining triple is balanced in general, so the theorem
    only bounds `c/a`, not `H`.  Using the zero pair as the small term
    leads to linear H1_0 (`rad(H(H±1))≤CR`), which is **false**
    (note 42); the quadratic H1_0_2 (`≤C R^2`) is open and sufficient,
    so the case is open
    (`notes/32_n5_zero_pair.md`).
23. **Zero-pair descent**: removing a zero pair `{1,-1}` reduces `n` by
    two and preserves `H`.  Iterating reaches a zero-pair-free core;
    in the uncovered case `z=0` with no other nonzero small pair
    **descends to a subproblem of** the open no-small-pair core; this
    is a one-way reduction, not an equivalence or a solution
    (`notes/33_zero_pair_descent.md`).
24. The **`F`-comparison** `F(CR)≤C₁(C)F(R)` is proved by compactness;
    the former hypothesis (H2) is no longer a gap
    (`notes/34_F_comparison.md`).
25. **Partition caution for H1_0**: the family
    `(1,-1,2^k+1,-1,-2^k)` gives a huge ratio only when one uses the
    zero pair; it also has the nonzero small pair `(2^k+1,-2^k)`
    containing `H`, and the reduction uses that pair with ratio `1`
    (`notes/35_H1_0_failure.md`).
26. **Partition caution for H1**: the family
    `(1,1,2^m,-1,-(2^m+1))` has the small pair `(2^m,-(2^m+1))`
    containing `H`; the huge `rad(2^m+3)/2` is an artifact of using
    `(1,1)` (`notes/36_H1_failure.md`).
27. **Linear H1 is false**: the valid family
    `(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, gives
    `R_bc^+/R = rad(2^a+3^b)/6`, which is unbounded by Evertse's
    `S`-unit theorem (note 42).  The **quadratic** H1_2 is open and not
    refuted: the certified record is `Q=R_bc/R²≥4335.13` at
    `(a,b)=(300,180)`; it is sufficient
    (`notes/37_H1_valid_failure.md`, `notes/39_F_quadratic_comparison.md`).
28. **Linear H1_0 is false**: the valid family
    `(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`, has only the zero pair and `H`
    off all pairs; `rad(2^a+3^b+1)/6` is unbounded (note 42).  The
    **quadratic** H1_0_2 is open and sufficient; the current record is
    `Q=R_bc/R²=86.8055` at `(a,b)=(98,64)`
    (`notes/38_H1_0_valid_failure.md`, `notes/61_H1_0_2_hunt.md`).
29. **Quadratic `F`-comparison**: `F(CR^2)≤C₂(C)F(R)` is proved on
    paper in note 39 and **formalized in Lean** with a crude explicit
    constant `C₂(C)=100+log(max(C³,C·C0²))/log 2`
    (`lean/FourTermABC/QuadraticComparison.lean`), and wrapped as
    `conditional_n5_log_quadratic` for `R'=C R²`
    (`lean/FourTermABC/ConditionalN5Quadratic.lean`).  This is what lets
    the conditional theorem use H1_2/H1_0_2
    (`notes/39_F_quadratic_comparison.md`).
30. **H1_2 is not a combinatorial lemma**: it contains the uniform
    bound `rad(2^a+3^b)/rad(2^a+3^b-2)≤36C`, a uniform
    S-unit/radical problem.  Trivial size bounds, one-sided abc
    estimates, and fixed-`S` finiteness do not suffice; a proof would
    be research-level (`notes/40_H1_2_obstruction.md`).

## Status

- **Notes only.** No peer-reviewed publication; the Lean project contains
  the coprimality lemma, the Step-1 reduction, the `R' | R` interface,
  `log_k^*`, the Theorem 2.2 axiom, Steps 3–4, the absorption step, the
  monotonicity of `F`, the comparison `F(R') ≤ C1 F(R)`, the auxiliary
  assembly lemmas, the final theorem `(★)`, Corollary 2
  (`log H ≪_ε rad^ε`), the uniform forms of both, the analytic
  `D`-chain of note 14 (`step3_div_D`, `step4_log_of_step3_D`,
  `step4_log_budget`), the full `D`-general theorem
  (`main_bound_uniform_D`, `corollary2_uniform_D`), the `α`-general
  theorem (`main_bound_uniform_alpha`, `corollary2_uniform_alpha`), and
  the combined `(α, D)` theorem (`main_bound_uniform_alpha_D`,
  `corollary2_uniform_alpha_D`).
- **Main results:**
  - `notes/04_four_term_weakened.md` — weakened pair condition for `n = 4`.
  - `notes/05_five_term_weak_triple.md` — conditional bound for `n = 5`.
  - `notes/06_n_term_conditional.md` — conditional bound for `n ≥ 5`.
- **Review:** each note has been reviewed by AI agents (consistency passes, not independent verification).
  The reviews found real errors (recorded in `notes/23_status.md`), not
  only cosmetic remarks; the latest round corrected the
  `rad(bc)`/`rad(abc)` confusion, note 27's false regrouping claim and
  note 28's small-pair reduction.  Continuity of `F` at truncation
  points is resolved in §1 of note 04 via `log_k^* = max(log_k, 1)`.
- **Referee log (session 2):** `notes/09_referee_log.md` records the checks
  of §1, the end of §3, and the numerical verification that `(W)` is
  strictly weaker than Theorem 1.6 (`computations/check_W_vs_Thm16.py`).

## Repository structure (selected)

    notes/
      01_setup.md                    -- definitions and conventions
      04_four_term_weakened.md       -- main lemma for n = 4 (α = 1/2)
      05_five_term_weak_triple.md    -- conditional bound for n = 5
      06_n_term_conditional.md       -- conditional bound for n >= 5
      07_attempt_recursion.md        -- documented failed attempt
      08_general_alpha.md            -- general α ∈ (0, 1]
      09_referee_log.md              -- referee log (session 2)
      10_lean_reduction_plan.md      -- plan for the Lean Step-1 reduction
      11_lean_analytic_plan.md       -- plan for the Lean analytic chain
      12_alpha_tradeoff.md           -- negative alpha: compact-uniformity/trade-off
      13_lean_formalization_summary.md -- module map, exact Lean statements
      14_subpoly_weakening.md        -- subpolynomial factor D(H)
      15_alpha_D.md                  -- the combined (alpha, D) condition
      16_theorem_2_2_feasibility.md  -- what closing Theorem 2.2 would take
      17_H_on_I_obstruction.md       -- no-go for repartitioning H-on-I
      18_J_ge_3_recursion.md         -- no-go for |J|>=3 (infinite family)
      19_small_singleton.md          -- new-radical obstruction for singleton route
      20_conditional_singleton.md    -- historical conditional lemma (linear)
      21_obstruction_map.md          -- map of the n>=5 open cases
      22_lean_n5_plan.md             -- Lean plan for conditional n=5
      23_status.md                   -- status after Lean/review cycles
      24_J_ge_3_reduction.md         -- |J|=3 reduces to the same barrier
      25_ramanujan_nagell.md         -- square examples and x^2+2=S-smooth
      26_sunit_finiteness.md         -- fixed-S finiteness vs uniform C
      27_auxiliary_sum_barrier.md    -- 2+2+1 regrouping keeps H; radical needed
      28_J4_small_pair.md            -- |J|=4 small pair: direct triple reduction
      29_general_J_reduction.md      -- every n>=5: one small-singleton triple
      30_conditional_n_ge_5.md       -- conditional n>=5 theorem (H1_2: R_bc<=C R^2)
      31_main_theorem_summary.md     -- summary: conditional theorem and status
      32_n5_zero_pair.md             -- n=5 zero pair: H1_0 false; H1_0_2 open
      33_zero_pair_descent.md        -- zero-pair descent to no-small-pair core
      34_F_comparison.md             -- proof of F(CR)<=C1(C)F(R)
      35_H1_0_failure.md             -- partition caution for H1_0
      36_H1_failure.md               -- partition caution for H1
      37_H1_valid_failure.md         -- H1 false: valid H-off-pair family
      38_H1_0_valid_failure.md       -- H1_0 false: valid zero-pair family
      39_F_quadratic_comparison.md   -- F(CR^2)<=C2(C)F(R); H1_2 sufficient
      40_H1_2_obstruction.md         -- H1_2 is a uniform S-unit/radical problem
      41_status_and_next.md          -- decision-oriented status/map
      42_linear_H1_false_Q_record.md -- linear H1 false; Q >= 4335 at (300,180)
      43_S_unit_CRT_obstruction.md   -- CRT p^m|H does not control rad(H+2)
      44_URC_anti_squarefree.md      -- URC is anti-squarefree; open
      45_squarefree_values_primer.md -- squarefree values: primer and URC link
      46_abc_conditional_URC.md      -- abc + powerful H would refute URC
      47_bounded_radH_impossible.md  -- bounded rad(H) infinite family impossible
      48_CRT_cannot_reach_threshold.md -- CRT size mismatch blocks rad(H)<=N^{1/2-d}
      49_W_monotonicity_proof.md     -- paper proof of the (W) monotonicity
      50_z0_is_another_URC.md        -- z=0 H1_0_2 is another radical-ratio wall
      51_lean_audit_findings.md      -- Lean audit and statement repairs
      52_method_map.md               -- what methods can/cannot attack H1_2/abc
      53_remaining_inputs.md         -- ledger of all remaining hypotheses
      54_H1_falsification_plan.md    -- what a disproof would require; barriers
      55_status_and_next_project.md  -- what remains and whether abc needs a new project
      60_formalization_note.md       -- markdown draft of the formalization note
      61_H1_0_2_hunt.md              -- Q=86.8 record and 5-adic caveats
      62_H1_polynomial.md            -- H1_A: any fixed polynomial bound suffices
      63_polynomial_small_pair_failure.md -- why polynomial smallness is not a weakening
      64_H1_poly_records.md          -- numerical Q_A records
      65_project_R_squarefull.md     -- Project R data report (source note)
      66_public_review.md            -- posting draft and review venues
    computations/
      README.md                      -- description of numerical experiments
      search_A1.py                   -- search for the remaining case H on I
      search_repartitioning_obstruction.py -- search for H-on-I obstructions
      search_R_lt_H_obstruction.py   -- H-on-I obstructions with R < H
      search_power_of_two_H_on_I.py  -- H = 2^k obstructions (smooth search)
      verify_H_on_I_family.py        -- explicit H-on-I family check
      verify_J_ge_3_family.py        -- infinite |J|>=3 family check
      check_R_double_prime_ratio.py  -- R_bc/R on the H-on-I families
      search_large_R_ratio.py        -- R_bc/R up to 10^7 (radical sieve)
      search_smooth_successor.py     -- all smooth-successor ratios
      search_smooth_neighbors.py     -- narrow smooth-neighbour ratios
      search_prime_power_neighbors.py -- prime-power neighbour ratios
      search_familyB_smooth.py       -- family-B smooth-neighbour ratios
      search_familyB_squares.py      -- family-B square sub-case
      search_H1_0.py                 -- H1_0 / zero-pair ratio scan
      search_H1_valid.py             -- valid H1 family (H off all pairs)
      search_H1_0_valid.py           -- valid H1_0 family (only zero pair)
      search_H1_2_exponent.py        -- Q=R_bc/R^2 scan; K>2 examples
      search_H1_2_large.py           -- larger Q scan (a,b<=50)
      search_H1_2_mixed.py           -- Q scan for 2^a,3^b / 2^a,5^c / 3^a,5^c
      search_H1_2_primes.py          -- Q scan with bases 7 and 11
      search_Q_smooth_filter.py      -- targeted smooth-H Q>793 search
      search_H1_2_extra.py           -- Q scan with bases 13,17,19
      enumerate_x2_plus_2.py         -- complete x^2+2=S-smooth list
      check_W_vs_Thm16.py            -- (W) vs Theorem 1.6, explicit separators
      results_W_vs_Thm16.txt         -- saved output of the above
      search_H1_0_2.py               -- zero-pair Q records (Pollard Rho)
      results_H1_0_2.txt             -- saved output of the above
      search_squarefull_2_3.py       -- Project R: Z_lb(2^a+3^b)
      results_squarefull_2_3.txt     -- saved Project R output
    lean/
      README.md                      -- Lean project overview and module map
      FourTermABC/                   -- Lean modules
    README.md
    AI_DISCLOSURE.md
    LICENSE                           (dual: MIT for code, CC BY 4.0 for text/data)
    LICENSE-CC-BY-4.0                 (for text)

## Roadmap

- [x] Weakened pair condition for `n = 4` (note 04).
- [x] Numerical verification that `(W)` is strictly weaker than Theorem 1.6
      (note 04, §5.4; `computations/check_W_vs_Thm16.py`).
- [x] Conditional bound for `n = 5` (note 05).
- [x] Conditional bound for `n ≥ 5` with `|J| = 2` and `H` attained on `J` (note 06).
- [ ] Remaining case for `n = 5`: `H` attained on `I` (the triple side).
      The simple repartitioning to the pair-side case is ruled out by
      `notes/17_H_on_I_obstruction.md`; a different argument is needed.
      Numerical experiments in `computations/` probe which additional
      hypotheses (`A1'`, `A1'''`, etc.) are typical.
- [ ] Recursion for `|J| ≥ 3` in note 06.  The simple repartitioning to
      `|J| = 2` is ruled out by `notes/18_J_ge_3_recursion.md`; the
      small-singleton route hits a new-radical obstruction
      (`notes/19_small_singleton.md`); the linear estimate
      `R_bc^+ ≤ C R` (H1) is **false** (note 42).  The quadratic H1_2
      (`≤C R^2`) is open, sufficient (note 39), and not refuted: the
      certified record is `Q≥4335.13` at `(a,b)=(300,180)`.  For every
      `n ≥ 5` with a **nonzero** small pair, note 29 gives one triple;
      the `|J| = 4` small-pair subcase is stronger (`R_bc≤R`, note 28).
      The `z=0` case: for `n=5` linear H1_0 is **false** (note 42), and
      quadratic H1_0_2 is open (note 38), so it is open (note 32); for
      `n≥6` it descends to a subproblem of the open no-small-pair core
      (note 33).  The consolidated map is
      `notes/21_obstruction_map.md`.
- [ ] Lean assembly of the full conditional `n = 5` theorem.  The
      H-off core is formalized in `N5HOff.lean` (divided triple, PSM,
      absorption, linear and H1_2 quadratic interfaces); `W`
      monotonicity and both `F` comparisons are in Lean.  What remains
      is the concrete `HOffData` labeling/smallness inputs, the H1_2
      hypothesis, and assembling H-off + H-on + `z=0` into one
      five-term statement (`notes/22_lean_n5_plan.md`).
- [x] Lean formalization of the Step-1 reduction of note 04
      (`lean/FourTermABC/Reduction.lean`, no `sorry`).
- [x] Lean formalization of `rad` and the `R' | R` interface
      (`lean/FourTermABC/Radical.lean`).
- [x] Lean formalization of `log_k^*` and its basic truncation lemmas
      (`lean/FourTermABC/LogStar.lean`).
- [x] Theorem 2.2 as a clearly marked axiom
      (`lean/FourTermABC/Theorem22.lean`).
- [x] Steps 3–4 in logarithmic form
      (`lean/FourTermABC/Analytic.lean`).
- [x] Absorption of `log_3^* c = o(log log c)`
      (`lean/FourTermABC/Absorption.lean`).
- [x] Monotonicity of `F` on `[C0, ∞)` (Step 5,
      `lean/FourTermABC/Step5.lean`).
- [x] Comparison `F(R') ≤ C1 F(R)` with explicit constants
      (`lean/FourTermABC/Comparison.lean`).
- [x] Auxiliary assembly lemmas (`lean/FourTermABC/Assembly.lean`).
- [x] Final theorem `(★)` (`lean/FourTermABC/Main.lean`, `main_bound`).
- [x] Corollary 2 (`log H ≪_ε rad^ε`):
      `lean/FourTermABC/Corollary2.lean` (`corollary2`).
- [x] Uniform forms `main_bound_uniform`, `corollary2_uniform`
      (`lean/FourTermABC/Uniform.lean`).
- [x] Subpolynomial weakening of the pair condition
      (`notes/14_subpoly_weakening.md`).
- [x] Analytic `D`-chain of note 14 in Lean
      (`step3_div_D`, `step4_log_of_step3_D`, `step4_log_budget`).
- [x] Full `D`-general `main_bound` / `corollary2` (note 14,
      `lean/FourTermABC/UniformD.lean`).
- [x] The combined `(α, D)` condition (`notes/15_alpha_D.md`).
- [x] Lean formalization of the general `α` (note 08,
      `lean/FourTermABC/UniformAlpha.lean`).
- [x] Lean formalization of the combined `(α, D)` condition (note 15,
      `lean/FourTermABC/UniformAlphaD.lean`).
- [ ] Conditional proof of Theorem 2.2 from Matveev's linear forms in
      logarithms (feasibility study in
      `notes/16_theorem_2_2_feasibility.md`).
- [x] Lemma 1 + Corollary 2 formalized modulo the axiom
      `theorem_2_2` (Theorem 2.2 of Pasten–Sepúlveda-Manso); no `sorry`.
- [ ] Unconditional bound for `n = 5` (open).

## Lean formalization

The Lean 4 project in `lean/` formalizes the analytic chain of note 04,
conditional on Theorem 2.2 of Pasten–Sepúlveda-Manso (the only axiom).

```
cd lean
lake build
```

Main public theorems:

- `FourTermABC.main_bound_uniform` — `(★)` with a constant uniform in the
  quadruple;
- `FourTermABC.corollary2_uniform` — `log H ≪_ε rad(x₁x₂x₃x₄)^ε`, also
  uniform;
- `FourTermABC.main_bound_uniform_D` and
  `FourTermABC.corollary2_uniform_D` — the `D`-general versions of
  note 14;
- `FourTermABC.main_bound_uniform_alpha` and
  `FourTermABC.corollary2_uniform_alpha` — the `α`-general versions of
  note 08;
- `FourTermABC.main_bound_uniform_alpha_D` and
  `FourTermABC.corollary2_uniform_alpha_D` — the combined `(α, D)`
  versions of note 15.

`#print axioms FourTermABC.corollary2_uniform` reports only `propext`,
`Classical.choice`, `theorem_2_2`, `Quot.sound`; there is no `sorry`.  See
`lean/README.md` and `notes/13_lean_formalization_summary.md` for the
module map and exact statements.

## AI disclosure

See `AI_DISCLOSURE.md`. In short: AI (DeepSeek) was used as an auxiliary tool
for structuring, checking algebraic manipulations, and drafting routine
lemmas. All key mathematical steps and conclusions are reviewed by the human
author, who takes responsibility for the content.

## License

- Textual content (notes, proofs, documentation): **CC BY 4.0**
  (see `LICENSE-CC-BY-4.0`).
- Code (including `computations/` and future Lean): **MIT** (see `LICENSE`).

## Reference

    H. Pasten, R. Sepúlveda-Manso,
    "On the abc and the abcd conjectures", arXiv:2406.05083.

## Contributing

Comments, corrections, and counterexamples are welcome via GitHub issues.
Please do not submit AI-generated "proofs" without independent verification.
