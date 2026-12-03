# Zero-pair descent: a classification, not a solution

The universal reduction of note 29 needs a nonzero small pair.  This
note treats the zero-pair case by descent.  The conclusion is a
**classification**: `z=0` with no other nonzero small pair is
a one-way descent to a subproblem of the no-small-pair problem.  It
does not solve that core.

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

## 3. A one-way descent

Suppose the original tuple has a nonzero small pair
`0<|x_p+x_q|≤T(H)`.  Then note 29/30 applies **directly to the
original tuple**; no descent is needed.

Suppose the original tuple has **no** nonzero small pair, and only a
zero pair.  Removing the zero pair cannot create a nonzero small pair:
a pair of remaining terms was already a pair of the original tuple.
Hence the core has **no** small pair.  This gives the one-way
implication

```
z=0 and no nonzero small pair   ⇒   a no-small-pair core.
```

The **converse is false**.  Adding `{1,-1}` preserves pairwise
coprimality, `H`, and `R` (since `rad(±1)=1`), but it can create a
**new** nonzero small pair with an existing term.  Example at
`τ=1/2`: the core `(1,3,7,-11)` is pairwise coprime, sums to zero,
`H=11`, and has no small pair (`T(11)≈2.34`); adding `{1,-1}` gives
`(1,3,7,-11,1,-1)`, which has the small pairs `1+1=2` and `-1+3=2`.
So the constructed tuple is in the note-29 covered regime, not in the
uncovered one.

## 4. What the descent proves

- The uncovered `z=0` case reduces to a **subproblem** of the
  no-small-pair problem; it is at most as hard as that problem.
- The converse is not established: a general no-small-pair theorem
  need not produce a `z=0` tuple in the uncovered class, because
  adding `{1,-1}` may create a nonzero small pair.
- In particular, `n=5`, `z=0` is the `m=3` core.  If the core is
  balanced, the naive Theorem 2.2 application is vacuous (note 32).
  The linear estimate `rad(H(H±1))≤CR` (H1_0) is not refuted, but only
  has a large lower bound (note 38); the quadratic H1_0_2 is open
  (note 39), so this case is open.

## 5. Consequence

- If the original tuple has a nonzero small pair: note 29/30.
- If it has only a zero pair: it descends to a no-small-pair core;
  this is a one-way reduction to a subproblem, not an equivalence.
- `z=0` is a classification, not a new combinatorial case.
- `n=5`, `z=0` is not closed by Theorem 2.2 alone; linear H1_0 only has
  a lower bound (note 38), and quadratic H1_0_2 is open (note 39), so
  the case is open (note 32).
