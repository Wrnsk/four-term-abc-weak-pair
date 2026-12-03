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

Targeted `S`-unit searches push further, and they **refute** any small
constant bound; the ratio grows with `S`:

| `S` (primes) | smooth `b = a+1` | hits | max `R''/R` |
|---|---|---|---|
| `≤ 17` | 919 814 | 12 549 | `6.877` |
| `≤ 19` | 2 088 013 | 31 214 | `6.877` |
| `≤ 23` | 4 254 753 | 67 900 | `17.356` |
| `≤ 29` (`a ≤ 10^14`) | 4 633 644 | 86 446 | `58.289` |
| `≤ 31` (`a ≤ 10^14`) | 7 826 886 | 151 938 | `58.289` |
| `≤ 37` (`a ≤ 10^14`) | 12 408 241 | 248 798 | `58.289` |
| `≤ 31` (`a ≤ 10^15`) | 13 723 431 | 240 575 | `58.289` |

The `S ≤ 23` example:

```
a = 13 287 035 238 784,
H = 26 574 070 477 571,

a       = 2 · 1801 · 32003,
a + 1   = 5 · 7 · 11 · 23,
2a + 1  = 3 · 211 · 52561 · 798713,
R''/R   = 17.355768868813... .
```

The `S ≤ 29` example:

```
a = 84 397 424 534 527,
H = 168 794 849 069 057,

a       = 13 · 103 · 179 · 389,
a + 1   = 2 · 7 · 17 · 29,
2a + 1  = 3 · 5 · 11 · 211 · 1 616 112 299,
R''/R   = 58.289255932... .
```

In both cases `H` is prime and `H ≡ 5 (mod 6)`; the factorizations and
the ratios were checked independently by trial division.

**Retracted conjecture.**  The guess
`R''/R ≤ 4573/665 ≈ 6.877` (equality at `H=13721`) is **false**.  The
data show `6.877 → 17.356 → 58.289` as `S` grows, then **no further
increase** at `31`/`37` (and at `N=10^15`, `S≤31`); any uniform
constant would have to be at least `58.289`, and monotonic growth with
`S` is not established.  The observed maximum is stable at `58.289`
across these ranges, but no new conjecture is claimed after the
`6.877` one failed.

**What is *not* refuted.**  Note 20's lemma has the weaker hypothesis
`R'' ≤ R^{1+o(1)}`, and the examples do not contradict it.  For the
`58.289` example, `log(R''/R)/log R ≈ 0.066`, so
`R'' ≈ R^{1.066}`; a subpolynomial growth is still compatible with the
data.  The searches refute a uniform **constant** `C`, not the
`o(1)`-version.  Whether `R''/R` is unbounded, or only grows like a
power `R^{o(1)}`, is open.

### 2.2 Family B

For `H=2a+3` (`a=(H-3)/2`),

```
R''/R = rad(2(a+1)) / (rad(a) · rad(a+2)).
```

The old maximum `5.196` at `H=140453` (`a=5^2·53^2`,
`a+2=3^5·17^2`) is **not** the record.  A targeted S-smooth search
(`S ≤ 53`, `a ≤ 10^12`, 12 036 382 smooth `a`, 72 hits) finds:

```
a       = 7 263 025 = 5^2 · 7^4 · 11^2,          rad(a)     = 385,
a + 2   = 7 263 027 = 3^11 · 41,                 rad(a+2)   = 123,
2a + 2  = 14 526 052 = 2 · 37 · 61 · 1609,       rad(2a+2)  = 7 263 026,
H       = 14 526 053   (prime, H ≡ 5 mod 12),

R''/R   = 153.374004856... .
```

So family B also refutes any small constant; together with family A,
any uniform `C` must be at least `153.374`.  A streaming search with
`S ≤ 47`, `a ≤ 10^13` gives 57 hits and the same maximum `153.374`;
no larger value appears.

**Square structure.**  Both family-B records have `a = x^2`:

```
x = 265   -> a = 70 225,    a+2 = 70 227  = 3^5·17^2,   ratio 5.196,
x = 2695  -> a = 7 263 025, a+2 = 7 263 027 = 3^11·41,    ratio 153.374.
```

For `a=x^2`, `R''/R = rad(2(x^2+1)) / (rad(x) rad(x^2+2))`, so large
ratios require `x` and `x^2+2` to be S-smooth — a Ramanujan–Nagell-type
condition.  A targeted search over `S`-smooth `x` with `S ≤ 61`,
extended to `x ≤ 3·10^9` (the full range with `H=2x^2+3 < 2^64`,
so Miller–Rabin is deterministic), again gives **10 hits**; the
maximum is still `153.374` at `x=2695`, and the other solutions
(`x=23,82`) have small ratios.  No larger square example appears in
this range.  This suggests the records are sparse S-unit solutions,
not a generic construction.

The `o(1)` version is still not refuted: for this example
`log(R''/R)/log R ≈ 0.185`, i.e. `R'' ≈ R^{1.185}`.

Why: for family A,
`R''/R = 2 · rad(H-2) / (3 · rad((H-1)/2) · rad((H-3)/2))`, so a large
ratio requires `H-2` to have a large prime while the two consecutive
numbers `(H-3)/2`, `(H-1)/2` are smooth.  For family B the denominator
involves `(H+1)/2` and `(H-3)/2`.  Making consecutive numbers smooth is
an `S`-unit condition, so large ratios are rare and number-theoretic in
nature.

The data do **not** support a small uniform constant: family A reaches
`58.289` and family B reaches `153.374`, so any common `C` must be at
least `153.374`.  Whether `R'' ≤ C R` holds for some (larger) `C` is
open and may be false.  If it holds (or if `R'' ≤ R^{1+o(1)}`), the
small-singleton reduction would give a bound of the desired shape;
without it, the route remains blocked.  Note that `R·H^{o(1)}` is
**not** enough: if `log R ≪ log H`, then `R''` can be much larger than
`R` without `F(R'')/F(R)` staying bounded.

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
than `H`.  In the prime family the triple is coprime, but `R''` can
still exceed `R` (`H=13721` is an example), so the fallback is not
confined to non-coprime tuples.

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
