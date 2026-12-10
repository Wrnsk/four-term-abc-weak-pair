# Failed weakening: polynomial small pair

Date: 2026-12-11.  Status: negative result; do not use.

## 1. The tempting claim

One might try to replace the exponential small-pair hypothesis

```
|s| <= H / exp((log H)^tau (log_2^* H)^alpha / D(H))
```

by the polynomial saving

```
|s| <= H^{1-delta},   0 < delta < 1.
```

For `n=4` this does give a valid theorem: applying PSM Theorem 2.2 to
the triple with small term `a=|s|` and largest term `c=H` yields

```
delta log H / log_2^* H <= exp(kappa F(R_bc)),
```

hence `log H <= exp((kappa+epsilon) F(R))` after solving
`L/log L <= A`.

## 2. Why it is not a weakening

For the project's range `0 < tau < 1`,

```
H / exp((log H)^tau)  >>  H^{1-delta}
```

for large `H`.  Indeed `delta log H` dominates `(log H)^tau` when
`tau < 1`.  So the exponential threshold is **larger** (a weaker
hypothesis) than the polynomial one.  The polynomial version is a
stronger assumption, not a weakening.  It is only a weakening for
PSM's `tau > 1` regime.

The finite range where polynomial is weaker is absorbed into the
constant and is irrelevant asymptotically.

## 3. Why direct PSM fails for the H-off n=5 case

Even with a small pair, one cannot apply PSM directly to
`(a,b,s)`:

- **Coprimality fails.**  Example `(1,1,32,-15,-19)`: `H=32`,
  the only small pair is `(1,1)` with sum `2`, `a=32`, `b=-34`,
  `d=gcd(a,s)=2`; the triple `(32,-34,2)` is not pairwise coprime.
  The division by `d` and the divided triple `(16,-17,1)` are
  essential.
- **The largest term need not be `H`.**  Example
  `(1,1,143,-64,-81)`: `H=143`, `s=2`, `a=143`, `b=-145`, so
  `|b|>H`.  The divided triple is `(143,-145,2)` and its largest term
  is `145`, not `H`.  The divided-triple proof survives via
  `c'<=2H/d` and `log_2^*c' <= log_2^*H+1`, but the naive ordering is
  wrong.

## 4. What survives

- The polynomial small-pair route is valid for `n=4` but is not a
  weakening for `tau<1`.
- For H-off `n=5`, polynomial smallness gives **no radical bound**.
  The Evertse family `(1,1,H,-2^a,-3^b)` has `s=2<=H^{1-delta}`, yet
  `R_bc/R = rad(2^a+3^b)/6` is unbounded.  An independent radical
  hypothesis (`H1_A`) is still required.
- The genuine weakening remains `H1_A`: any fixed polynomial radical
  bound suffices; see `notes/62_H1_polynomial.md`.

Recommendation: keep the exponential small-pair hypothesis; do not
replace it by polynomial saving.
