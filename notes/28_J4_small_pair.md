# `|J| = 4` with a small pair: a direct three-term reduction

For `|J| = 3` note 24 reduces to a small-singleton triple.  For
`|J| = 4` there is a **positive** reduction when a pair containing
`H` has a small sum: the three-term abc theorem applies directly to
that pair, and the non-coprimality of the auxiliary pair sums is
irrelevant.

This corrects an earlier version of this note, which treated the
non-coprimality of the full quadruple as an obstruction.

## 1. Setup

Let `J = {a,b,c,d}`, `|J| = 4`, `H = max |x_i|` attained on `J`, and

```
z := Σ_{i∈I} x_i = -(a+b+c+d),        |z| small.
```

Suppose a pair containing `H`, say `(a,b)` with `|a| = H`, has small
sum

```
s := a + b,        |s| small.
```

(If `H` is on `b`, interchange `a` and `b`.)

## 2. The direct triple

The three integers

```
s,  -a,  -b
```

sum to zero.  They are pairwise coprime: `gcd(a,b)=1` by the ambient
pairwise coprimality, and

```
gcd(s,a) = gcd(a+b,a) = gcd(b,a) = 1,
gcd(s,b) = gcd(a+b,b) = gcd(a,b) = 1.
```

The largest absolute value is `H` (since `|s|` is small), and the
smallest is `|s|`.  So Theorem 2.2 applies to the triple
`(|s|, |a|, |b|)` and gives

```
log(H/|s|) / log_2^*(H)  ≤  exp( κ F(R'') ),                 (28.1)
R'' := rad(s · a · b).
```

The auxiliary terms `z` and `c+d` do **not** appear.  In particular,
the full quadruple `(a,b,z,c+d)` does not need to be pairwise
coprime; the H-on-pair reduction only uses the triple `(s,-a,-b)`.

## 3. The radical

We have

```
R'' = rad(s) · rad(a) · rad(b)
```

because `s=a+b` is coprime to `a` and `b`.  Since `a,b` are original
`J`-terms, `rad(a)·rad(b)` divides `R`.  Hence

```
R'' ≤ R · rad(s) ≤ R · |s|.                                  (28.2)
```

The only new factor is the small pair sum `s`:

- if `s` is bounded (e.g. constant), then `R'' ≤ C R` and the
  three-term bound gives the desired `exp(C' F(R))`;
- if `|s| ≤ R^{o(1)}`, then `R'' ≤ R^{1+o(1)}` and the same
  subpolynomial transfer applies;
- in the worst case `|s| ≤ T(H)`, so `R'' ≤ R·T(H)`, which is much
  smaller than the `R·H^2` fallback of note 19.

## 4. Example

```
(17, -15, 7, -11, 1, 1),    J = {17,-15,7,-11},  z = 2.
```

It is pairwise coprime, `H=17`, `J`-sum `= -2`, `z=2`, and the pair
`(17,-15)` has sum `s=2`.  The triple is `(2,-17,15)`, pairwise
coprime; `R''=rad(2·17·15)=510`, while
`R=rad(17·15·7·11)=19635`.  The full quadruple `(17,-15,2,-4)` is not
pairwise coprime (`gcd(2,-4)=2`), but it is not used.

## 5. What remains

The reduction requires a pair containing `H` with a **small sum**.  If
every pair containing `H` has a large sum, this direct triple is not
available, and one falls back to the auxiliary-sum barrier of note 27.
The parity observation of the earlier version (all six terms odd,
`z` and `c+d` even) only affects the **complement** case of the
four-term lemma; since `H` is on the pair, that case is not needed.

So `|J| = 4` splits into:

1. a small pair containing `H`: direct three-term reduction, with
   auxiliary radical controlled by the small sum `s`;
2. no such pair: auxiliary-sum barrier (note 27).

This is a genuine subcase reduction, not a no-go.
