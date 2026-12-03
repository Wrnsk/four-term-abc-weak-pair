# The `|J| = 3` case: the same small-singleton barrier

Note 18 shows that the natural repartitioning to `|J| = 2` fails for
`|J| = 3`.  This note records a **different observation**: the
complementary equation itself is a three-term equation with a small
singleton.  It is not a new combinatorial reduction; it identifies the
same radical barrier as in note 19.

## 1. Setup

Let `J = {a,b,c}` with `|J| = 3`, let `H` be the global maximum of the
five/six-term tuple and assume it is attained on `J` (so
`H = max(|a|,|b|,|c|)`), and let `z` be the complementary sum:

```
z := Σ_{i∈I} x_i = -(a+b+c),        |z| small.
```

Relabel within `J` and flip all signs if necessary so that `|a| = H`.
Assume `z ≠ 0` and `z + a ≠ 0` (equivalently `b + c ≠ 0`), and put

```
d := gcd(z, a),   z_1 := z/d,   a_1 := a/d,   w := (z + a)/d.
```

Then

```
b + c = -(z + a),        z + a + (b + c) = 0,
```

and after division,

```
z_1 + a_1 - w = 0.                                      (24.1)
```

The three terms `z_1`, `a_1`, `-w` are pairwise coprime:
`gcd(z_1,a_1)=1` by construction, and
`gcd(z_1,w)=gcd(a_1,w)=1`.  This is exactly the division step of
note 20; it is needed in general.  Example: `(15,-7,-11,1,1,1)` has
`z=3`, `a=15`, `gcd(z,a)=3`.

Let

```
c' := max(|z_1|, |a_1|, |w|).
```

Since `a_1 = H/d`,

```
c' ≥ H/d,        hence        H ≤ c' · d.               (24.2)
```

## 2. The auxiliary radical

The radical of the divided triple divides

```
R'' = rad(z · a · (z + a)).
```

It is not always `≤ R = rad(x_1 · ... · x_n)`.  The auxiliary factor is
`z + a = -(b+c)`, a sum of two original `J`-terms; it can have primes
not in `R`.  Also `rad(z)` can be new: the example
`(5,11,-19,1,1,1)` has `z = 3` and `R = 5·11·19`, so `3 ∤ R`.

**Example with `R'' > R`.**  The note 18 family

```
(H, -(H+1)/2, -(H-3)/2, -1, -1, 1),    J = {1,2,3},  z = -1,
```

gives the triple `(-1, H, -(H-1))`, so

```
R'' = rad(H(H-1)),
R   = rad(H · (H+1)/2 · (H-3)/2).
```

For `H = 17`: `R = 357`, `R'' = 34` (the prime `2` is new, but
`R'' < R`).  For `H = 53`: `R = 795`, `R'' = 1378`, so `R'' > R`.
The ratio is the family-B ratio of note 19.  The old maximum `5.196`
at `H=140453` is not the record: a targeted family-B search
(`S≤53`, `a≤10^12`) finds `R''/R = 153.374` at
`a = 7 263 025`, `H = 14 526 053`.  So family B also refutes any small
constant.  Both records have `a=x^2`; the structure is the
Ramanujan–Nagell equation `x^2+2=S-smooth` of note 25.

## 3. Conditional consequence

Define `(W)` for the divided triple:

```
a' ≤ c' / exp( (log c')^τ · sqrt(log_2^* c') ),
```

where `a'` is the smallest of `|z_1|, |a_1|, |w|`.  Assume:

1. `(W)` holds and `c' > 1`;
2. `R'' ≤ C R`;
3. there is an integer `R' ≥ C R` with
   `F(R') ≤ c_1 · F(R)` for some `c_1 > 0` (the compactness comparison
   of note 20, Step 4);
4. `d ≤ H^{1-η}` for some `0 < η < 1`.

Then applying the triple transfer with `R'` gives

```
log c' ≤ exp(κ F(R')),
```

and the comparison plus the return (24.2) give

```
log H ≤ exp(C_1 F(R)).
```

This is the same conditional shape as the `H`-on-`I` case.  The general
`|J| = 3` case needs the division by `d` and the return; it is **not**
automatically the coprime case, and the note does not claim that
`d = 1` is WLOG.  The constant hypothesis `R'' ≤ C R` is numerically
challenged (note 19: `R''/R` reaches `17.356` and `58.289` for larger
smooth sets), but the weaker `R'' ≤ R^{1+o(1)}` is not refuted (the
`58.289` example has exponent `≈ 1.066`).  The conditional statement
above is written with the constant form; replacing condition 2 by
`R'' ≤ R^{1+o(1)}` gives the weak form, which is not refuted.

## 4. Consequence for the search for a "new reduction"

The remaining obstruction is not the partition combinatorics.  For
`|J| = 3`, the obvious three-term grouping produces an auxiliary sum
`b+c` whose radical is not controlled by `R`.  A genuinely new
combinatorial reduction would have to avoid such a sum; the note 18
family shows that the obvious repartitionings do not.

This is the same conclusion as note 19: the open cases are blocked by
a radical estimate, not by a missing case split.  For `|J| ≥ 4` one
can group the `J`-terms into sums of two or three terms; each grouping
introduces an auxiliary sum whose radical is not controlled by `R`.
No reduction is proved for `|J| ≥ 4`.
