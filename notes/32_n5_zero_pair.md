# The `n = 5` zero-pair case

The universal reduction of note 29 needs a nonzero small pair sum.
For `n = 5`, the remaining case `z=0` is **not** open: it reduces to
Theorem 2.2 applied to the complementary triple.

## 1. Setup

Let `x_1, ..., x_5` be pairwise coprime nonzero integers with

```
x_1 + ... + x_5 = 0,        H = max |x_i|.
```

Suppose the small pair has zero sum, say `x_4 + x_5 = 0`.  Pairwise
coprimality forces

```
{x_4, x_5} = {1, -1}.
```

The other three terms satisfy

```
x_1 + x_2 + x_3 = 0.
```

They are pairwise coprime, so they form a three-term abc triple.  Let
`c = max(|x_1|,|x_2|,|x_3|)`.  Since the pair is `{1,-1}` and `H ≥ 2`,
we have `c = H`.

## 2. Theorem 2.2

Theorem 2.2 applies to the triple `(x_1,x_2,x_3)` and gives

```
log(c/a) / log_2^*(c)  ≤  exp( κ F(R_3) ),
R_3 = rad(x_1 x_2 x_3) ≤ R = rad(x_1 ... x_5).                (32.1)
```

Here `a` is the smallest of the three absolute values.  Since
`R_3 ≤ R`, the `F`-absorption of note 04, Steps 3–4 yields

```
log H ≤ exp(C F(R))                                           (32.2)
```

for a constant `C` depending only on `κ, τ, α` (and the `D`-rate).
No radical estimate (H1) is needed in this case.

## 3. Consequence

For `n = 5`:

- nonzero small pair sum: note 29/30, conditional on (H1)/(H2);
- zero small pair sum: Theorem 2.2 on the complementary triple, with
  `R_3 ≤ R`; no (H1) needed.

So the `n=5` case has **no `z=0` gap**.  For `n ≥ 6`, note 33 iterates
the removal of `{1,-1}` pairs to a zero-pair-free core; the case then
reduces to the no-small-pair core, which is open (it contains the
no-small-pair four-term problem).

## 4. What this does not do

This does not prove the full `n≥5` theorem: for `n≥6` the zero-pair
case is still open.  It only shows that the main `n=5` case is not
affected by the `z=0` obstruction.
