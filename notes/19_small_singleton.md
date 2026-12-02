# The small-singleton route: where it hits a new radical

Notes 17 and 18 show that the natural repartitioning reductions fail for
the `H`-on-`I` case and for `|J| ≥ 3`.  A natural next attempt is a
**small-singleton lemma**: an `(m+1)`-term equation

```
z + x_1 + ... + x_m = 0
```

with one term `z` small, instead of a small **pair** sum.  This note
records what the straightforward reduction gives, and where it fails.

## 1. The natural reduction

Consider the `H`-on-`I` family of note 17:

```
x_1 + x_2 + x_3 = z,        |z| small.
```

Equivalently,

```
(-z) + x_1 + (x_2 + x_3) = 0.
```

This is a three-term equation with the small term `-z` and two other
terms `x_1` and `x_2 + x_3`.  If these three terms are pairwise coprime,
Theorem 2.2 applies to the triple

```
a = |z|,   b = |x_2 + x_3|,   c = |x_1|,
```

provided the signs line up.  This is the orientation `0 < z < x_1`
(which holds in the prime family, where `z = 2` and `x_1 = H`); for
general `z` one orders the three absolute values as in note 20.  In
this orientation Theorem 2.2 gives

```
log(|x_1|/|z|) / log_2^*(|x_1|)  ≤  exp( κ F(R'') ),
R'' := rad( z · x_1 · (x_2 + x_3) ).                     (19.1)
```

The `log_2^*` denominator is not optional: Theorem 2.2 is stated with
it (note 20, (20.5)), and note 20 absorbs it separately.

Note that `x_2 + x_3 = z - x_1`, so

```
R'' = rad( z · x_1 · (x_1 - z) ).                        (19.2)
```

## 2. The problem: `R''` is not bounded by `R`

The desired bound is in terms of

```
R = rad(x_1 x_2 x_3 x_4 x_5),
```

not `R''`.  The new factors are `rad(x_1 - z)` **and** `rad(z)`; neither
need divide `R`.  `x_1 - z` is a **difference** of two terms, and
`z = -(x_4+x_5)` is a sum of the small-pair terms, so both can have new
prime factors.

Concrete examples from note 17:

| `H` | `z` | `x_1 - z` | `R` | `R''` |
|---|---|---|---|---|
| `32` | `4` | `28 = 2^2·7` | `30` | `14` |
| `256` | `2` | `254 = 2·127` | `66` | `254` |
| `1024` | `6` | `1018 = 2·509` | `510` | `3054` |

In the first case `R'' < R`; in the second and third `R'' > R`, and the
new primes `127`, `509` are not in `R`.  So (19.1) is **not** a bound in
terms of `R`.

There is a second problem in those three `R < H` examples: the triple
`(-z, x_1, x_2+x_3)` is not even pairwise coprime.  For `H = 32`,
`z = 4` and `x_1 = 32` have `gcd = 4`; for `H = 256` and `H = 1024`,
`gcd(z, x_1) = 2`.  So Theorem 2.2 does not apply to them at all; the
table only shows that `R''` can exceed `R`.

In the **prime** family of note 17 the triple *is* coprime: `z = 2`,
`x_1 = H` is odd, and `x_2+x_3 = -(H-2)` is odd, so all three terms are
pairwise coprime.  There, however, `R'' < R`:
`H = 17` gives `R = 714`, `R'' = 510`; `H = 23` gives `R = 7590`,
`R'' = 966`.  So the prime family does not exhibit the new-radical
problem; the `R < H` family does, but it also fails coprimality.

### 2.1 Numerical behaviour of `R''/R`

The ratio is not obviously unbounded.  A search over the two families
(`computations/search_large_R_ratio.py`, `H ≤ 10^7`) gives:

- family A (prime `H ≡ 5 mod 6`): maximum `R''/R ≈ 6.877`
  (at `H = 13721`), second largest `≈ 4.728` (at `H = 6602753`),
  with no upward trend in `H`;
- family B (`H ≡ 5 mod 12`): maximum `R''/R ≈ 5.196`
  (at `H = 140453`), second largest `≈ 3.630` (at `H = 1906253`),
  again no trend.

The earlier trial-division search up to `2·10^5` gave the same maxima;
the radical-sieve search extends the range to `10^7` without finding a
larger ratio.

Three targeted `S`-unit searches push further:

- `search_smooth_successor.py`: **all** `a ≤ 10^15` with `a+1`
  `S`-smooth (919 814 smooth `b = a+1`), `a ≡ 1 mod 3`, and
  `H = 2a+3` prime.  There are 12 549 hits; the maximum is again
  `6.877` at `a = 6859 = 19^3`, `H = 13721`; the second largest is
  `2.868` at `a = 4 802 079 232`.  No larger ratio appears.  This
  search contains both of the next two as sub-cases.
- `search_smooth_neighbors.py`: the narrower case where **both** `a`
  and `a+1` are `S`-smooth.  There are only 14 such family-A pairs;
  the maximum ratio among them is `0.714` (at `a=7`, `H=17`).
- `search_prime_power_neighbors.py`: the sub-case `a=p^k`, `k ≥ 2`.
  There are 1 962 689 such prime powers and 6 hits; the maximum is
  again `6.877` at `a = 6859 = 19^3`.

The record `H=13721` is thus explained: `a+1 = 6860 = 2^2·5·7^3` is
very smooth, `rad(a)=19`, and `H-2 = 13719 = 3·17·269` contributes a
large prime.  The targeted searches give no evidence of growth beyond
this isolated spike.

**Conjecture (family A).**  For every prime `H ≡ 5 (mod 6)`,

```
R''/R  ≤  4573/665  ≈  6.877,
```

with equality at `H = 13721` (`a = 19^3`).  The evidence is the
exhaustive search to `10^7` and the smooth-successor search to
`10^15`; this is a conjecture, not a theorem.

Why: for family A,
`R''/R = 2 · rad(H-2) / (3 · rad((H-1)/2) · rad((H-3)/2))`, so a large
ratio requires `H-2` to have a large prime while the two consecutive
numbers `(H-3)/2`, `(H-1)/2` are smooth.  For family B the denominator
involves `(H+1)/2` and `(H-3)/2`.  Making consecutive numbers smooth is
an `S`-unit condition, so large ratios are rare and number-theoretic in
nature.

This suggests that an **unconditional bound `R'' ≤ C R`** for these
families is plausible, but it is not proved.  If it holds (or if
`R'' ≤ R^{1+o(1)}`), the small-singleton reduction would give a bound
of the desired shape; without it, the route remains blocked.  Note that
`R·H^{o(1)}` is **not** enough: if `log R ≪ log H`, then `R''` can be
much larger than `R` without `F(R'')/F(R)` staying bounded.

If one only uses the trivial bounds `rad(z) ≤ |z| ≤ H` and
`rad(x_1 - z) ≤ |x_1 - z| ≤ H` (in the orientation `0 < z < x_1`), one
gets

```
R'' ≤ R · H^2.
```

To turn this into a bound on `log H` one must first divide by
`d = gcd(z,x_1)` as in note 20, because the triple may fail
coprimality; after that division the abc bound gives
`log H ≪_ε (R H^2)^ε = R^ε H^{2ε}`.  This is a subexponential bound in
`H` but **not** the desired `log H ≪_ε R^ε` when `R` is much smaller
than `H`.  (In the prime family, where the triple is coprime, one has
`R'' < R` anyway, so this fallback is not the relevant case.)

## 3. What would be needed

A small-singleton lemma of the required strength would need one of:

1. an estimate `R'' = rad(z · x_1 · (x_1 - z)) ≤ R^{1+o(1)}` for the
   tuples in question.  A bound on `rad(x_1 - z)` alone is **not**
   enough: `R''` also contains `rad(z)`, which need not divide `R`
   (note 20, §4);
2. a different decomposition in which the auxiliary term is a product of
   the original `x_i`, not a difference;
3. a version of the abc bound that controls the radical of a **sum**
   `x_i + x_j` in terms of the radicals of the summands — which is
   essentially a new abc-type input, not a formal manipulation.

None of these is available in the present toolkit.  This is the same
"new radical" wall that blocks the naive non-coprime four-term route in
note 17, §5, item 1.

## 4. Relation to the earlier no-gos

- Note 17: repartitioning fails; the triple reduction above is an
  alternative, but it changes `R` to `R''`.
- Note 18: for `|J| = 3`, the analogous reduction uses the small term
  `z`, `x_1`, and the pair sum `x_2+x_3`, again producing the auxiliary
  term `x_1+z` (or `x_1-z`, depending on the sign convention).
- Note 04's four-term lemma avoids this because all three terms of its
  abc triple are **original** `x_i` (Case A: `(|y|,|x_2|,|x_1|)`;
  Case B: `(|y|,|x_4|,|x_3|)`), not an auxiliary sum.  Their radical
  therefore divides `R` by pairwise coprimality.  A small **singleton**
  does not have this property: the auxiliary term `x_1 - z` is a
  difference.

## 5. Conclusion

The small-singleton route is not a formal consequence of Theorem 2.2.
It reduces the problem to controlling
`R'' = rad(z · x_1 · (x_1 - z))`, which contains both `rad(z)` and
`rad(x_1 - z)`; either can introduce new primes (examples above).  A
genuine small-singleton lemma would need a new input about radicals of
sums, or a different decomposition.  This is a research-level
obstruction, not a missing case split.
