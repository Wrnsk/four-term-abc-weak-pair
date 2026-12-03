# `|J| = 4` with a small pair: a coprimality obstruction

For `|J| = 3` note 24 reduces to a small-singleton triple.  For
`|J| = 4` there is a different natural attempt: if a pair containing
`H` has a small sum, the complementary pair also has a small sum, and
one can try the four-term lemma on a zero-sum quadruple.

This note shows that the natural quadruple is **not pairwise
coprime**, so the four-term lemma does not apply.  The obstruction is
coprimality, not the size of the auxiliary radical.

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

Then the complementary pair also has small sum:

```
c + d = -(z + s),        |c+d| ≤ |z| + |s|.
```

## 2. The natural quadruple

The four terms

```
a,  b,  z,  c+d
```

sum to zero.  The pair `(a,b)` has small sum `s`; the other two terms
`z` and `c+d` are also small.  This is exactly the shape to which the
four-term lemma of note 04 would apply.

But the lemma requires the four terms to be **pairwise coprime**.  In
the natural situation they are not.

## 3. The parity obstruction

Consider the case `n = 6`, so `I` has two terms.  In a pairwise
coprime zero-sum tuple of six integers, **all terms are odd**: at most
one term can be even (two even terms share the factor `2`), but one
even plus five odd has odd sum, contradicting sum zero.  Hence
`z = x_5+x_6` is even, and `s = a+b` and `c+d = -(z+s)` are even.
Therefore

```
gcd(z, c+d) ≥ 2,
```

so the quadruple `(a,b,z,c+d)` is **not** pairwise coprime, and the
four-term lemma cannot be applied.

Concrete example:

```
(17, -15, 7, -11, 1, 1),    J = {17,-15,7,-11},  z = 2.
```

It is pairwise coprime, `H=17`, `J`-sum `= -2`, `z=2`, the pair
`(17,-15)` has sum `2`, and the complementary pair `(7,-11)` has sum
`-4`.  The natural quadruple is `(17,-15,2,-4)`, with
`gcd(2,-4)=2`; it is not pairwise coprime.

## 4. What this shows

- The `|J| = 4` small-pair attempt does **not** reduce to the
  four-term lemma by a formal manipulation.
- The obstacle is not the size of an auxiliary radical (here the
  auxiliary sums are small) but the **coprimality** of the auxiliary
  small terms.
- A non-coprime four-term lemma with small auxiliary terms would be
  needed.  That is a different input from the S-unit radical estimate
  of notes 19/26.
- The example shows the obstruction is real, not a bookkeeping issue.

## 5. Relation to the other cases

- `|J| = 3`: small-singleton triple; auxiliary sum of size `H`
  (note 24), S-unit wall.
- `|J| = 4` with a small pair: auxiliary sums are small, but the
  quadruple is not coprime; a non-coprime four-term lemma is needed.
- `H`-on-`I`: auxiliary-sum barrier of note 27.

The three cases hit three different walls; none is a missing case
split.
