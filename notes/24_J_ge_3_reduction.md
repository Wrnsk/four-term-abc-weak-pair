# The `|J| = 3` case: the same small-singleton barrier

Note 18 shows that the natural repartitioning to `|J| = 2` fails for
`|J| = 3`.  This note records the **other** natural reduction: the
complementary equation itself becomes a three-term equation with a
small singleton.  It is the same barrier as in note 19, not a new
combinatorial case.

## 1. Setup

Let `J = {a,b,c}` with `|J| = 3`, `H = max(|a|,|b|,|c|)`, and let `z` be
the complementary sum:

```
z := Σ_{i∈I} x_i = -(a+b+c),        |z| small.
```

Assume `z ≠ 0` and `|a| = H` (after relabelling and flipping signs).
If `gcd(z,a) = 1`, the triple below is already coprime.  If
`d = gcd(z,a) > 1`, divide the triple by `d` as in note 20; the
argument applies to the divided triple, and the return to `H` uses
`H ≤ c*d` and `d ≤ H^{1-η}`.  The coprime case is the clean one; the
example `(15,-7,-11,1,1,1)` has `z=3`, `gcd(z,15)=3`, so the division
is genuinely needed in general.

Then

```
b + c = -(z + a),
```

so the complementary equation is the three-term equation

```
z + a - (z + a) = 0.
```

The three terms `z`, `a`, `-(z+a)` are pairwise coprime:
`gcd(z,a)=1` by assumption, and
`gcd(z,z+a)=gcd(a,z+a)=1`.

Let `c' = max(|z|, |a|, |z+a|)`.  Since `|a| = H`,

```
c' ≥ H.
```

## 2. The auxiliary radical

The radical of this triple is

```
R'' = rad(z · a · (z + a)).
```

It is **not** bounded by

```
R = rad(x_1 · ... · x_n)
```

in general.  The new factor is `z + a = -(b+c)`, a sum of two original
`J`-terms, and it can have primes not in `R`.  This is the same
"auxiliary sum" wall as in note 19 (`x_1 - z`).

Concrete example: the note 18 family

```
(H, -(H+1)/2, -(H-3)/2, -1, -1, 1),    J = {1,2,3},  z = -1.
```

Here the triple is `(-1, H, -(H-1))`, so

```
R'' = rad(H(H-1)),
R   = rad(H · (H+1)/2 · (H-3)/2).
```

For `H = 17`, `R = 3·7·17 = 357`, while `R'' = rad(17·16) = 2·17 = 34`
(the prime `2` is new).  The ratio `R''/R` is the family-B ratio of
note 19; its observed maximum up to `10^7` is `5.196` at
`H = 140453`.  The targeted `10^15` searches in note 19 are for
family A; family B has not been searched that far.

## 3. Conditional consequence

Assume:

1. the (possibly divided) triple satisfies `(W)`;
2. `R'' ≤ C R`;
3. the comparison `F(C R) ≤ C_1(C) F(R)` (as in note 20, Step 4);
4. in the non-coprime case, `H ≤ c*d` and `d ≤ H^{1-η}` as in
   note 20.

Then applying the triple transfer with `R' = C R` and using the
comparison gives

```
log H ≤ exp(C_1 F(R)).
```

This is the same conditional shape as the `H`-on-`I` case, with
`d = 1` (no division is needed here, because the triple is already
coprime by assumption).

So `|J| = 3` is **not** harder than `H`-on-`I`: both reduce to a
radical estimate for an auxiliary sum, plus `(W)`.

## 4. Consequence for the search for a "new reduction"

The remaining obstruction is not the partition combinatorics.  For
`|J| = 3`, every natural three-term reduction produces an auxiliary
sum `b+c` whose radical is not controlled by `R`.  A genuinely new
combinatorial reduction would have to avoid such a sum, and the note 18
family shows that the obvious repartitionings do not.

This is the same conclusion as note 19: the open cases are blocked by
a radical estimate, not by a missing case split.
