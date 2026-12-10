# Computations

This directory contains numerical experiments supporting the notes in `../notes/`.

## `search_squarefull_2_3.py`

Project R: maps the squarefull part of `H = 2^a + 3^b`.  For primes
`p <= P_MAX` it computes the lower bound
`Z_lb = prod p^(v_p(H)-1)` over `v_p(H)>=2`, hence
`H/rad(H) >= Z_lb`.  Run

    python3 search_squarefull_2_3.py 300 200 300 400

and see `../notes/65_project_R_squarefull.md` for the records.  This is
a lower-bound scan, not a proof of `rad(H) >= H^{1-epsilon}`.

## `search_H1_0_2.py`

Searches the zero-pair family `(1,-1,H,-2^a,-3^b)`,
`H=2^a+3^b`, for records of

    Q = rad(H+1) / (36 rad(H))

(the quadratic H1_0_2 ratio).  Uses Miller--Rabin and Pollard Rho, so
no external CAS is needed.  Run

    python3 search_H1_0_2.py 85 3.0

where the first argument is the bit-size cap and the second is the
per-number factorization timeout.  Results go to
`results_H1_0_2.txt`.

The current record is `Q=86.8055` at `(a,b)=(98,64)`, verified in
`../notes/61_H1_0_2_hunt.md`.  Finite records do not decide H1_0_2.

## `search_A1.py`

Explores the `A1` case of `notes/06_n_term_conditional.md`:
`H` attained on the triple side `I = {1,2,3}`, `z = x_1 + x_2 + x_3` small,
and checks which of the relaxations `A1'` / `A1''` / `A1'''` tend to hold.

### Running

    python3 search_A1.py

Edit the constants `B`, `max_z`, `tau` at the bottom of the script:

- `B`: bound on `|x_i|`. `B = 30` gives a quick scan; `B = 100` takes minutes.
- `max_z`: bound on `|z|`. `5` is a reasonable default.
- `tau`: parameter in condition (c). **Important:** for `tau = 1` the condition
  is essentially unsatisfiable for `H > 15`; use `tau = 0.5` (or smaller)
  to find actual examples.

### What it computes

For each quintuple `(x_1, ..., x_5)` with:
- pairwise coprime, non-zero, `sum = 0`,
- `H = max|x_i|` attained on `I = {1,2,3}`,
- `|z| ≤ max_z`,

the script checks:

- **A1'** (`a1_prime`): is `gcd(z, x_i) = 1` for all `i ∈ I`?
- **A1''** (`a1_double_prime`): is there a pair inside `I` that is small
  in the sense of Theorem 1.6 of Pasten–Sepúlveda-Manso?
- **A1'''** (`a1_triple_prime`): is `rad(z) | R`?

If `require_c = True`, only quintuples satisfying condition (c) of note 06
are kept; if `False`, all quintuples with `|z| ≤ max_z` are kept (this is
the "near-miss" analysis).

### Caveats

- **Not exhaustive.** The search is bounded by `B` and `max_z`.
  It is meant to reveal **typical behaviour**, not to prove anything.
- **`tau = 1` finds almost nothing.** See the discussion in the notes:
  condition (c) is exponentially restrictive. Use `tau ≤ 0.5` for useful data.
- **No guarantee of coverage of the interesting regime.** The most
  interesting quintuples (large `H`, very small `z`) may be beyond `B`.

## `search_repartitioning_obstruction.py` and `verify_H_on_I_family.py`

These support `notes/17_H_on_I_obstruction.md`, which studies the
remaining `H`-on-`I` case of the `n = 5` problem and the natural
attempt to repartition so that `H` is attained on the pair side `J`.

The note gives an explicit family: for primes `H ≡ 5 (mod 6)`, `H ≥ 11`
(at `H = 5`, `z = 2 > T(5)`, so it is not a witness),

    (H, -(H-1)/2, -(H-3)/2, -3, 1).

It sums to zero, is pairwise coprime, has `z = 2`, has the small pair
`(-3,1)`, and every pair containing `H` has sum at least `(H+1)/2` in
absolute value.  For `τ = 1/2` and `H ≥ 11`, the threshold
`T(H) = H / exp((log H)^τ sqrt(log_2^* H))` satisfies
`T(H) < H/2 < (H+1)/2`, so the pair `(-3,1)` is small but no pair with
the maximum is small.  For general `τ < 1` the same holds for
`H ≥ H₀(τ)`.  Hence no repartitioning with `H` on the pair side can
satisfy condition (c) of note 05.

- `verify_H_on_I_family.py` checks the family for primes
  `H ≡ 5 (mod 6)` up to `300`, and prints `T(H)`, `2 ≤ T(H)`, and the
  minimum of `|H + x_k|`.
- `search_repartitioning_obstruction.py` searches small quintuples for
  the same obstruction under the actual threshold, for
  `τ = 0.5, 1, 2`.
- `search_R_lt_H_obstruction.py` restricts to the nontrivial regime
  `R < H` and finds, for example, `(32, -27, -1, -5, 1)` with
  `z = 4`, `R = 30`, `T(32) ≈ 4.016`, and smallest pair with the
  maximum `5 > T(32)`.
- `search_power_of_two_H_on_I.py` searches `H = 2^k` with smooth
  `A, B, A-z` and small `C`, and finds `R < H` obstructions for
  `H = 32, 256, 1024` (e.g. `(1024, -289, -729, -5, -1)`, `z = 6`,
  `R = 510`, `T ≈ 26.263`, smallest pair with `H` is `295`).

## `check_R_double_prime_ratio.py`

Supports `notes/19_small_singleton.md`.  Theorem 2.2 uses `rad(bc)`,
so the sharp ratio is `R_bc/R`:

    family A (z=2):   R_bc = rad(H·(H-2)),
    family B (z=-1):  R_bc = rad(H·(H-1)).

The old `R''` in the first versions included `rad(z)`; for family A
that is `rad(2H(H-2))`, twice `R_bc`.

Several versions:

- `check_R_double_prime_ratio.py` — trial division, `H <= 2·10^5`;
- `search_large_R_ratio.py` — radical sieve, `H <= 10^7`;
- `search_smooth_successor.py` — all `a` with `a+1` S-smooth,
  `H=2a+3` prime; default `S<=31`, `a<=10^15` (13 723 431 smooth
  `b`, 240 575 hits, max `29.145`);
- `search_smooth_neighbors.py` — narrower family-A case where both
  `a` and `a+1` are S-smooth;
- `search_prime_power_neighbors.py` — sub-case `a=p^k`, `k >= 2`
  (including `p^2` up to `p <= sqrt(10^15)`);
- `search_familyB_smooth.py` — streaming family-B search over
  S-smooth `a` and `a+2` (`S <= 47`), `a >= 2`, no `H`-prime filter
  (note 18's family is defined for all `H≡5 mod 12`), up to
  `a <= 10^13`; 140 hits (57 with `H` prime), max `153.374`, second
  `19.694`;
- `search_familyB_squares.py` — the square sub-case `a=x^2`,
  `x^2+2` S-smooth (`S <= 61`), streaming up to
  `x <= 3,037,000,499` (`H < 2^64`); only `x ≡ ±1 mod 6` are valid
  family-B tuples; 15 hits, max at `x=2695`;
- `enumerate_x2_plus_2.py` — complete enumeration of
  `x^2+2 = 2^a·3^b·17^c·41^d ≤ 10^16` (14 solutions).

With `H <= 10^7`, family A has maximum `3.438` at `H=13721` and family
B has maximum `5.196` at `H=140453`; no larger ratios appear up to
`10^7`.  The broad smooth-successor search with primes `<= 17` finds
12 549 hits up to `10^15` and maximum `3.438`; with primes `<= 23`
(4 254 753 smooth `b`, 67 900 hits) it finds `8.678`; with primes
`<= 29` (4 633 644 smooth `b`, 86 446 hits, `b <= 10^14`) it finds
`29.145`; the runs `<= 31`/`<= 37` at `b<=10^14`, and `<= 31` at
`b<=10^15`, give no larger value):

    a = 84 397 424 534 527,
    H = 168 794 849 069 057,
    R_bc/R = 29.145...

(Here `R_bc = rad(H(H-2))`, the theorem radical; the earlier `58.289`
was the overestimate `rad(2H(H-2))/R`, twice this.)

So the earlier constant conjecture `R_abc/R <= 4573/665` is false, and
any uniform constant would be at least `29.145` (family A).  Family B
gives an even larger value: `search_familyB_smooth.py` finds, among
12 036 382 smooth `a` (`S≤53`, `a≥2`, `a≤10^12`; 178 hits without an
`H`-prime filter, 72 with `H` prime),

    a = 7 263 025, H = 14 526 053, R_bc/R = 153.374004856...

So any common constant is at least `153.374`.  The weaker
`R_bc <= R^{1+o(1)}` is not refuted: the two examples have exponents
`~1.055` and `~1.185`, compatible with `o(1)`.  Whether `R_bc <= C R`
holds for a larger constant, or the ratio is unbounded, is open; this
is numerical evidence, not a proof.

## `verify_J_ge_3_family.py`

Verifies the infinite `|J| >= 3` family of `notes/18`: for
`H = 5 (mod 12)`, `H >= 5`,

    (H, -(H+1)/2, -(H-3)/2, -1, -1, 1)

sums to zero, is pairwise coprime, has max `H`, `z = -1`, and every pair
containing `H` has sum at least `(H-1)/2`.  For `tau = 1/2` the script
checks `1 <= T(H) < min pair`.  Running:

    python3 verify_J_ge_3_family.py

The family is a proof for all `H` in the progression; the script is a
numerical check of the algebraic conditions.

### Running

    python3 verify_H_on_I_family.py
    python3 search_repartitioning_obstruction.py

### Caveats

The family is a proof, not a numerical observation; the search is only
supporting evidence.  The search is bounded by `N = 25` and is not
exhaustive.

## `check_W_vs_Thm16.py`

Verifies that the weakened pair condition `(W)` of
`notes/04_four_term_weakened.md` is strictly weaker than the hypothesis of
Theorem 1.6 of Pasten–Sepúlveda-Manso:

    (W)     m  <=  H / exp((log H)^tau * sqrt(log_2^*(H)))
    T1.6    m  <=  H / exp((log H)^tau * log_2^*(H))

where `m = min_{i<j} |x_i + x_j|`. All logarithms are computed with `decimal`
at 80 significant digits, so comparisons near the thresholds are reliable.

### Running

    python3 check_W_vs_Thm16.py

The saved output is in `results_W_vs_Thm16.txt`.

### What it finds

- The smallest `H` for an admissible quadruple in the gap
  `H/exp(log_2^* H) < m < H/exp(sqrt(log_2^* H))` is `H = 25`, e.g.
  `(1, 7, 17, -25)`, `m = 8`. It satisfies `(W)` for `tau = 0.02` and
  fails Theorem 1.6 for *every* `tau > 0`.
- A fixed-`tau = 1/2` separator is `(1, 3, 31, -35)`, `H = 35`, `m = 4`.
- A large fixed-`tau = 1/2` example is
  `(1, 999999, 4005000001, -4006000001)`, `H ~ 4*10^9`, `m = 10^6`; the
  gap is not a small-`H` artifact.
- The script also re-checks the Step-1 reduction (triple `a+b=c=H`,
  `R' = rad(bc) | R`), searches all quadruples with `|x_i| <= 25`, and
  searches the family `(1, m, H-m-1, -H)` up to `H = 5000`.

### Caveats

- The examples show that the hypothesis is non-vacuous and strictly weaker;
  they do not show that the resulting bound `(★)` is numerically strong for
  those quadruples. (For small `H`, `(★)` is trivially true.)
- The script checks the hypothesis-side comparison only; it does not
  numerically evaluate the bound `(★)` itself.

## H1/H1_0/H1_2 scans

These scripts support notes 35–39:

- `search_H1_0.py` — zero-pair ratio scan.
- `search_H1_valid.py` — valid H1 family `(1,1,H,-2^a,-3^b)`.
- `search_H1_0_valid.py` — valid H1_0 family `(1,-1,H,-2^a,-3^b)`.
- `search_H1_2_exponent.py` — `Q=R_bc/R²` and `K` for `(2^a,3^b)`.
- `search_H1_2_large.py` — the same for `a,b≤50`.
- `search_H1_2_mixed.py` — mixed bases `2,3,5`.
- `search_H1_2_primes.py` — bases `7,11`.
- `results_H1_2_large.txt` — saved output of the large scan.
- `search_CRT_Q.py` — CRT `p^m | H` construction; negative for `Q`.

The certified record is now `Q≥4335.13` at `(a,b)=(300,180)`
(note 42); the older `793.36` at `(2^18,3^13)` was a sampling
plateau, not evidence for bounded `Q`.  H1_2 remains open.