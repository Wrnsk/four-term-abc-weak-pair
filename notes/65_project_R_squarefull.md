# Project R: squarefull part of 2^a + 3^b

Date: 2026-12-11.  Status: computational mapping, not a proof.

## 1. What was computed

For `H = 2^a + 3^b`, `2 <= a <= 300`, `1 <= b <= 200`,
`H < 2^400`, and primes `p <= 300`, we computed the lower bound

```
Z_lb(H) = product_{p^e || H, e>=2} p^(e-1)  <=  Z(H) = H/rad(H).
```

The script is `computations/search_squarefull_2_3.py`; the data are in
`computations/results_squarefull_2_3.txt` (5998 pairs with
`Z_lb > 1`).

This is only a **lower bound** on the squarefull part: prime powers
`p^e` with `p > 300` are invisible, and the remaining cofactor may
also contain squares.

## 2. Records

Largest `Z_lb`:

```
Z_lb      bits(H)   (a,b)      pattern        valid
14641     300       (187,189)  11^5           no
6925      119       (118,24)   5^3 * 277^2    no
5719      233       (84,147)   7^2 * 19^2 * 43^2  no
4913      61        (41,38)    17^4           yes
4913      181       (123,114)  17^4           yes
4913      302       (205,190)  17^4           yes
4459      67        (66,15)    7^4 * 13^2    no
4205      201       (200,110)  5^2 * 29^3    yes
3125      102       (98,64)    5^6           yes
2401      107       (89,67)    7^5           yes
```

The `17^4` family appears at `(41,38)`, `(123,114)`, `(205,190)`;
these are congruence classes, not isolated points.

## 3. Scaling

Maximum of `log Z_lb / log H` by bit range:

```
bits       max exponent   example
1-50       0.5000         5 at (4,2)
51-100     0.2036         17^4 at (41,38)
101-150    0.1143         5^6 at (98,64)
151-200    0.0729         7^5 at (154,35)
201-250    0.0602         5^2*29^3 at (200,110)
251-300    0.0462         11^5 at (187,189)
301-350    0.0407         17^4 at (205,190)
```

Valid zero-pair tuples only show the same decay.  The record exponent
is decreasing roughly like a negative power of `log H`, not growing.

Largest valuations seen:

```
p=5: e=6, p=11: e=5, p=7: e=5, p=17: e=4,
p=13: e=4, p=19,29,31,37,41,43: e=3.
```

No prime power with exponent growing linearly in `a` was found.

## 4. Interpretation

The data are consistent with

```
Z(H) <= H^{o(1)},   i.e.   rad(H) >= H^{1-o(1)},
```

but they do **not** prove it.  A single family with `Z(H) ~ H^delta`
for fixed `delta > 0` would refute the target; none was found.  The
fixed-prime-power families (`p^e || 2^a+3^b`) have `e` growing much
more slowly than `a`, so their `Z` contribution is `H^{o(1)}`.

The only general route to `rad(H) >= H^{1-epsilon}` for this family
known to us is abc itself: abc applied to `2^a+3^b=H` gives
`H <= K_epsilon rad(6H)^{1+epsilon}`, hence
`rad(H) >= c_epsilon H^{1-epsilon}`.

## 5. Limits

- The scan uses `p <= 300` only; large prime powers are missed.
- It computes a lower bound, not `Z(H)` exactly.
- Final exponent decay is empirical; finite data cannot prove
  `Z(H) = H^{o(1)}`.
- The target `rad(2^a+3^b) >= H^{1-epsilon}` is a special abc case;
  Project R maps the squarefull part but does not approach a proof.

## 6. What Zsigmondy gives (the algebraic ceiling)

For `a=b=p` with `p>5` prime, put `H=2^p+3^p`.  A primitive prime
divisor `q` of `2^p-(-3)^p` (Zsigmondy) satisfies
`q = 1 mod 2p`, hence `q >= 2p+1`.  Since `q | H`,

```
rad(H) >= 2p+1.
```

But `H < 3^{p+1}`, so `p >= c log H`; this is only

```
rad(H) >= c' log H,
```

not `H^delta`.  The same argument for `a=dm`, `b=dn` gives at best a
bound logarithmic in `d`, and `d` is logarithmic in `H` for balanced
exponents.  Thus the algebraic/Zsigmondy route has a hard ceiling far
below `H^{1-epsilon}`.

Recommendation: use Project R as a source of examples and families,
not as evidence for a proof strategy.
