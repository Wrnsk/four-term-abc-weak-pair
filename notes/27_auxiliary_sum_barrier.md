# The auxiliary-sum barrier for `H`-on-`I`

Notes 17–20 show that the natural reductions of the `H`-on-`I` case
fail or require a radical estimate for an auxiliary sum.  This note
makes the pattern systematic: any regrouping of the five terms into a
three- or four-term abc equation either loses `H` or introduces an
auxiliary sum whose radical is not controlled by `R`.

It is a structural no-go for **regrouping**, not a proof that no
conceivable argument can work.

## 1. Setup

```
x_1 + ... + x_5 = 0,        H = max |x_i|,        H on I = {1,2,3},
z := x_1 + x_2 + x_3 = -(x_4 + x_5),        |z| small,
R := rad(x_1 x_2 x_3 x_4 x_5).
```

A **regrouping** partitions `{1,...,5}` into blocks and replaces each
block by the sum of its elements; the resulting equation has one term
per block, and a three- or four-term abc theorem can be applied if the
block sums satisfy its hypotheses.

To keep `H`, the block containing the maximal element `x_1` must be a
**singleton** (or the block sum must still be of size `H`).  Since
`|z|` is small, the block containing `x_1` cannot also contain the
small complementary structure without changing the size.

## 2. The possible block patterns

Up to renumbering, a regrouping into at most four blocks is one of:

| pattern | blocks | what happens |
|---|---|---|
| `3+1+1` | `{x_1,x_2,x_3}`, `{x_4}`, `{x_5}` | `z` is the small term; the triple bounds `x_4,x_5`, not `H` |
| `2+2+1` | `{x_1,x_2}`, `{x_3,x_4}`, `{x_5}` | at least one pair sum is auxiliary |
| `2+1+1+1` | a pair plus three singletons | a pair sum is auxiliary |
| `3+2` | a triple and a pair | one of the two sums is auxiliary |
| `4+1` | a quadruple and a singleton | the quadruple sum is auxiliary |
| `1+1+1+1+1` | no reduction (five terms) | none, but no abc theorem available |

In the `3+1+1` pattern, if the triple block is `{x_1,x_2,x_3}`, its sum
is `z`; the other blocks are `x_4,x_5`.  The equation is

```
z + x_4 + x_5 = 0,
```

which is a three-term equation with **small term** `z`, not a small
pair.  The abc triple is `(z, x_4, x_5)`, and it bounds `max(|x_4|,|x_5|)`,
not `H`.

If instead the triple block contains `H` and two smaller terms (say
`{x_1,x_2,x_4}`), the complementary block is a pair sum
`x_3+x_5`, which is auxiliary.  The same happens in every pattern that
keeps `H` in a block of size `>1`.

## 3. The auxiliary radical

Every regrouping that keeps `H` and reduces to at most four terms
produces at least one **auxiliary sum** of the form `x_i+x_j` (or
`x_1-z`).  Its radical is not controlled by `R`:

- in the note 17 prime family, `x_2+x_3 = -(H-2)`; `rad(H-2)` can
  contain primes not in `R`;
- in the `R < H` examples, `x_2+x_3` has new primes;
- in note 24's family, the auxiliary sum is `b+c`.

Concrete: `H=17`, family `(17,-8,-7,-3,1)`, `R=rad(17·8·7·3)=714`;
`x_2+x_3=-15`, and `5 | 15` is not in `R`.  So `rad(x_2+x_3) ∤ R`.

## 4. Consequence

- A regrouping that keeps `H` in a singleton block and uses the small
  term `z` gives only a bound for the **small** side (`x_4,x_5`), not
  for `H`.
- A regrouping that keeps `H` and reduces the number of terms creates
  an auxiliary sum; the abc bound is then in terms of
  `rad(auxiliary sum)`, not `R`.
- The only way to avoid the auxiliary sum is to keep all five terms,
  for which no three/four-term abc theorem is available.

Therefore a genuinely new reduction needs one of:

1. a five-term abc-type theorem;
2. a four-term lemma with a **small singleton** and controlled
   auxiliary radical;
3. a radical estimate for the auxiliary sum (`R'' ≤ C R`), which is
   the S-unit wall of notes 19/26.

None is available in the present toolkit.

## 5. Relation to the earlier notes

- Note 17: repartitioning (a `2+2+1` regrouping) fails because no pair
  containing `H` is small.
- Note 19/20: the `3+1+1` regrouping with the small term `z` leads to
  `R'' = rad(z·x_1·(x_1-z))`; the auxiliary sum is `x_1-z`.
- Note 24: the `|J|=3` case is the same `3+1+1` regrouping with
  `z` small and `b+c` auxiliary.
- Note 26: the radical estimate is an S-unit problem.

The barrier is the same in all cases; the labels differ.
