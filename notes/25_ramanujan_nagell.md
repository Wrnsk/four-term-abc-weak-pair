# The square examples: a Ramanujan–Nagell-type (S-unit) equation

The family-B records of note 19 have `a = x^2`:

```
x = 265   -> a = 70 225,    a+2 = 70 227  = 3^5·17^2,   ratio 5.196,
x = 2695  -> a = 7 263 025, a+2 = 7 263 027 = 3^11·41,    ratio 153.374.
```

For `a=x^2`, the ratios below use the note-24 `z=-1` triple (the sum
of the three `I`-terms), so `R_bc=R''` and

```
R_bc/R = rad(2(x^2+1)) / (rad(x) · rad(x^2+2)),        H = 2x^2+3.
```

For the note-29 universal triple, which uses the small pair `(-1,-1)`
with sum `-2`, the same `x=2695` tuple gives
`R_bc^+ = rad(H(H-2))` and `R_bc^+/R ≈ 306.75`; the `153.374` value
belongs to the `z=-1` triple.

The large family-B ratios come from solutions of the
**Ramanujan–Nagell-type (S-unit) equation**

```
x^2 + 2 = y,        y S-smooth,
```

with `x` also having small radical (in the records, `x` is itself
S-smooth).

## 1. A complete list for a small `S` (for `y` only)

Take `S = {2,3,17,41}`.  Enumerating all S-smooth `y ≤ 10^16`
(14 611 values) and testing `y−2` for a positive square gives exactly
14 solutions `x ≥ 1` (plus the degenerate `x=0`, `y=2`):

| `x` | `y=x^2+2` | factorization of `y` | family-B ratio, if `x≡±1 mod6` |
|---|---|---|---|
| 1 | 3 | `3` | 0.667 |
| 2 | 6 | `2·3` | — (even `x`) |
| 4 | 18 | `2·3^2` | — (even `x`) |
| 5 | 27 | `3^3` | 1.733 |
| 7 | 51 | `3·17` | 0.028 |
| 10 | 102 | `2·3·17` | — (even `x`) |
| 11 | 123 | `3·41` | 0.090 |
| 22 | 486 | `2·3^5` | — (even `x`) |
| 24 | 578 | `2·17^2` | — (even `x`) |
| 71 | 5043 | `3·41^2` | 0.577 |
| 112 | 12546 | `2·3^2·17·41` | — (even `x`) |
| 194 | 37638 | `2·3^3·17·41` | — (even `x`) |
| 265 | 70227 | `3^5·17^2` | 5.196 |
| 2695 | 7263027 | `3^11·41` | **153.374** |

The list is complete for this `S` and this range because every
S-smooth `y` was enumerated.  The `x`-values are irregular:
`1,2,4,5,7,10,11,22,24,71,112,194,265,2695`; there is no visible
recurrence.

**Important:** this list only requires `y=x^2+2` to be S-smooth.  A
family-B tuple with radical set `S` also requires `x` to be S-smooth,
because `rad(a)=rad(x)`.  In particular, `x=2695=5·7^2·11` is **not**
S-smooth for `S={2,3,17,41}`; the `153.374` record corresponds to an
`S` containing `5,7,11,41`, not to this list.  The list explains the
shape of the equation, not the family-B record for this particular `S`.

Among the valid rows `x≡±1 mod6` (no primality of `H` is needed; note
18's family is defined for all `H≡5 mod12`), the ratios are
`x=1:0.667`, `x=5:1.733`, `x=7:0.028`, `x=11:0.090`, `x=71:0.577`,
`x=265:5.196`, `x=2695:153.374`.  The two records are `x=265` and
`x=2695`; `x=22` has a formal ratio `7.348` but is **not** a family-B
tuple (even `x`, and the six-term tuple fails pairwise coprimality).

## 2. The larger square search

For `S ≤ 61`, a streaming square search over `x ≤ 3,037,000,499` (the
full range with `H=2x^2+3 < 2^64`) must restrict to `x≡±1 mod6`.
There is no `H`-prime filter: note 18's family is defined for every
`H≡5 (mod 12)`, and the ratio formula does not use primality.  The 15
hits are

```
x = 1, 5, 7, 11, 13, 19, 23, 25, 41, 59, 95,
    265, 481, 2695, 4991,
```

with maximum `153.374` at `x=2695` and second `5.196` at `x=265`.
The composite-`H` hits (`x=11,13,19,25,41,59,95,481,4991`) have
ratios `<0.6`; the record is unaffected.  The `H`-prime subset is
`x=1,5,7,23,265,2695`.

## 3. Why this is an S-unit problem

The ring `Z[√−2]` is a unique factorization domain, and

```
x^2 + 2 = (x + √−2)(x − √−2).
```

If `x` is odd, the two factors are coprime up to units, so each is an
S-unit (not "an S-unit times a square"); if `x` is even,
`x^2+2 = 2·m` with `m` odd and a similar analysis applies after
adjoining `2` to `S`.  Thus the solutions are **S-unit equations** in
`Z[√−2]`.

For a fixed finite `S`, the S-unit equation has only finitely many
solutions, and effective bounds are available via linear forms in
logarithms (Baker).  But:

- the bounds are enormous;
- the set of solutions depends on `S`;
- the examples show no simple parametric family.

## 4. Consequence for the radical ratio

The family-B records are sparse S-unit solutions, not a generic
construction.  This is consistent with the numerical plateau:
enlarging `S` adds few solutions, and the largest ones grow slowly.
It does **not** prove that `R_bc/R` is bounded; it identifies the
number-theoretic structure behind the large values.

A proof of `R_bc ≤ C R` (or of `R_bc ≤ R^{1+o(1)}`) for family B would
require a uniform effective bound for these S-unit equations as `S`
varies, which is far beyond the elementary toolkit.  This is the same
wall as in note 19, now in a more explicit form.  The fixed-`S`
finiteness and the resulting `C(S)` are discussed in note 26.
