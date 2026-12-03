# `|J| = 4` with a small pair: a direct three-term reduction

For `|J| = 3` note 24 reduces to a small-singleton triple.  For
`|J| = 4` there is a **positive** reduction when a pair containing
`H` has a small sum: the three-term abc theorem applies directly to
that pair.  With the theorem's radical written correctly as `rad(bc)`
(not `rad(abc)`), the radical is already at most `R`, so no extra
radical estimate is needed.

## 1. Setup

Let `J = {a,b,c,d}`, `|J| = 4`, `H = max |x_i|` attained on `J`, and

```
z := Σ_{i∈I} x_i = -(a+b+c+d),        |z| small,
R := rad(x_1 · ... · x_n).                                    (28.1)
```

Suppose a pair containing `H`, say `(a,b)` with `|a| = H`, has small
sum

```
s := a + b,        |s| small.
```

If `s=0`, then `a=-b` and `gcd(a,b)=|a|=H`, so pairwise coprimality
forces `H=1`; this is trivial.  Assume `s≠0`.  (If `H` is on `b`,
interchange `a` and `b`.)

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

The largest absolute value is `H`; the term `s` is small.  Theorem 2.2
applies to the triple with small term `|s|` and gives

```
log(H/|s|) / log_2^*(H)  ≤  exp( κ F(R_bc) ),                 (28.2)
R_bc := rad(|a| · |b|).                                       (28.3)
```

Here `R_bc` is the theorem's radical `rad(bc)`: the small term `s` is
**not** included.  Since `a` and `b` are original `J`-terms,

```
R_bc = rad(a)·rad(b)  divides  R,     so  R_bc ≤ R.           (28.4)
```

No auxiliary radical and no `F(CR)` comparison appears.

## 3. Absorbing the small term

The theorem gives a bound for `H/|s|`, not directly for `H`.  Since
`|s| ≤ T(H)` with
`T(H) = H / exp((log H)^τ (log_2^* H)^α / D(H))`, we have
`log|s| ≤ log H − (log H)^τ / D(H)`, so for large `H`,

```
log|s| ≤ (1/2) log H.
```

From (28.2),

```
log(H/|s|) ≤ log_2^*(H) · exp(κ F(R_bc)).
```

With `log|s| ≤ (1/2) log H`, this gives

```
log H ≤ 2 log_2^*(H) · exp(κ F(R_bc)).
```

The factor `log_2^*(H)` is absorbed by the elementary absorption of
note 04, Steps 3–4: for every `ε > 0`,
`log_2^*(H) ≤ exp(ε F(R) + O(1))` for large `R`.  Hence

```
log H  ≤  exp((κ+ε) F(R) + O(1))                               (28.5)
```

for every `ε > 0`, and since `R_bc ≤ R`, this is the desired shape
with no radical hypothesis beyond Theorem 2.2.

If `|b| < |s|`, then `H = |a| ≤ |s| + |b| ≤ 2|s| ≤ 2T(H)`, which
forces `H` to be bounded (for large `H`, `2T(H)<H`); this compact case
is absorbed into the constant.  No separate theorem application is
needed.

## 4. Example

```
(17, -15, 7, -11, 1, 1),    J = {17,-15,7,-11},  z = 2.
```

It is pairwise coprime, `H=17`, `J`-sum `= -2`, `z=2`, and the pair
`(17,-15)` has sum `s=2`.  The triple is `(2,-17,15)`, pairwise
coprime; the theorem's radical is

```
R_bc = rad(17·15) = 255,
R    = rad(17·15·7·11·1·1) = 19 635,
```

so `R_bc ≤ R`.  The full quadruple `(17,-15,2,-4)` is not pairwise
coprime (`gcd(2,-4)=2`), but it is not used.

## 5. What remains

The small-pair reduction requires a pair containing `H` with a
**small sum**.  If every pair containing `H` has a large sum, this
direct triple is not available.  But the case is still not a new
combinatorial problem: choose `a` with `|a|=H` and use the triple

```
z,  a,  -(a+z),        z + a - (a+z) = 0.
```

The small term is `z` (the complementary sum), and the theorem radical
is

```
R_bc = rad(a · (a+z)) = rad(a · (b+c+d)).
```

This is the same shape as the `|J| = 3` reduction of note 24 and the
`H`-on-`I` reduction of note 19: a small singleton, with the auxiliary
sum `a+z = b+c+d`.  After dividing by `d=gcd(z,a)` as in note 20, the
divided triple is pairwise coprime.  The case therefore reduces to the
**quadratic** radical estimate `R_bc ≤ C R²` (H1_2, note 39), not to a
missing regrouping.  The linear form only has a large lower bound
(note 37).

The parity observation of an earlier version (all six terms odd, `z`
and `c+d` even) only affects the four-term-lemma complement case; it
is not needed for this triple.

So for `|J| = 4`:

1. a small pair containing `H`: reduced to Theorem 2.2 with radical
   `R_bc = rad(ab) ≤ R`, no extra radical input;
2. no such pair: reduced to the same small-singleton quadratic
   estimate `R_bc = rad(a(a+z)) ≤ C R²` (H1_2) as notes 19/24/39.

In both cases the combinatorics is complete.  The small-pair case is
unconditional in the radical estimate; the complement case needs the
quadratic H1_2 (note 39), which is open.  The linear H1 is not
refuted, but only has a large lower bound (note 37); the `|J|=4`
complement remains open.
