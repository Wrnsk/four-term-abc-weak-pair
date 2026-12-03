# Zero-pair descent: a classification, not a solution

The universal reduction of note 29 needs a nonzero small pair.  This
note treats the zero-pair case by descent.  The conclusion is a
**classification**: `z=0` with no other nonzero small pair is
equivalent to a no-small-pair core.  It does not solve that core.

## 1. Removing a zero pair

Let `H ≥ 2`.  Let `x_i + x_j = 0`.  Pairwise coprimality gives

```
|x_i| = gcd(x_i,x_j) = 1,
```

so `{x_i,x_j} = {1,-1}`.  Remove the pair.  The remaining `n-2` terms
still sum to zero and are pairwise coprime, and `H` is unchanged
(the removed terms are `±1`, not the maximum).

## 2. Descent

Iterate while the tuple contains a zero pair.  Each step reduces `n`
by two and preserves `H`.  The process terminates at a tuple

```
y_1 + ... + y_m = 0,        H = max |y_k|,
```

with **no zero pair**; `m ≡ n (mod 2)`, `m ≥ 3` (for `H ≥ 2`), and
`m` need not be small.

## 3. The key equivalence

Suppose the original tuple has a nonzero small pair
`0<|x_p+x_q|≤T(H)`.  Then note 29/30 applies **directly to the
original tuple**; no descent is needed.

Suppose the original tuple has **no** nonzero small pair, and only a
zero pair.  Removing the zero pair cannot create a nonzero small pair:
a pair of remaining terms was already a pair of the original tuple.
Hence the core has **no** small pair.  Conversely, adding `{1,-1}` to
a no-small-pair tuple preserves pairwise coprimality, `H`, and `R`
(since `rad(±1)=1`).

Therefore, in the uncovered case,

```
z=0 and no nonzero small pair   ⟺   a no-small-pair core.
```

So `z=0` is **not a new phenomenon**, but it is also **not a
reduction to a solved case**: it is exactly the open no-small-pair
problem, shifted by `{1,-1}`.

## 4. Hardness

Adding `{1,-1}` to a no-small-pair `m`-tuple produces a `z=0` tuple
with the same `R` and `H`.  Hence a proof of the `z=0` case at `m+2`
would imply the no-small-pair theorem at `m`.  The two problems are
equally hard.

In particular, `n=5`, `z=0` is the `m=3` core.  If the core is
balanced, the naive Theorem 2.2 application is vacuous (note 32); a
valid reduction needs the auxiliary-radical estimate
`rad(H(H±1))≤CR` (H1_0), or the case remains open.

## 5. Consequence

- If the original tuple has a nonzero small pair: note 29/30.
- If it has only a zero pair: equivalent to the no-small-pair core;
  open in general.
- `z=0` is a classification, not a new combinatorial case.
- `n=5`, `z=0` is not closed by Theorem 2.2 alone; it reduces to
  `(H1_0)` or is open (note 32).
