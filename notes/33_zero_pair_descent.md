# Zero-pair descent

The universal reduction of note 29 needs a nonzero small pair.  This
note handles the zero-pair case by **descent**: a zero pair is
`{1,-1}`, and removing it reduces `n` by two without changing `H`.
The descent terminates at a zero-pair-free core; the only open case is
a small core with no small pair.

## 1. Removing a zero pair

Let `x_i + x_j = 0`.  Pairwise coprimality gives
`|x_i| = gcd(x_i,x_j) = 1`, so

```
{x_i, x_j} = {1, -1}.
```

Remove the pair.  The remaining `n-2` terms still sum to zero and are
pairwise coprime, and

```
H' := max_{k ≠ i,j} |x_k| = H
```

unless `H = 1` (the trivial case).  So a zero pair can be deleted
without losing the maximal element.

## 2. Descent

Iterate: while the tuple contains a zero pair, remove it.  Each step
reduces `n` by two and preserves `H` (for `H ≥ 2`).  The process
terminates at a tuple

```
y_1 + ... + y_m = 0,        m ≥ 3,        H = max |y_k|,
```

with **no zero pair**.

- If the remaining tuple has a **nonzero** small pair, note 29/30
  applies to it:
  - `m ≥ 5`: the universal triple and (H1);
  - `m = 4`: note 04 four-term theorem (if the small pair exists);
  - `m = 3`: Theorem 2.2 directly (the `n=5` zero-pair case of
    note 32).
- If the remaining tuple has **no** small pair, the case is the open
  no-small-pair problem (the note 17/18 obstruction for `m=4`; the
  general no-small-pair problem for larger `m`).

## 3. Small cases

- `n = 5`, `z = 0`: one pair removed, `m = 3`; Theorem 2.2 (note 32).
- `n = 6`, `z = 0`: one pair removed, `m = 4`; if the four-term core
  has a small pair, note 04; otherwise the no-small-pair four-term
  case, which is open.
- Larger `n`: the descent stops at a zero-pair-free core of size
  `m ≡ n (mod 2)`, `m ≥ 3`.  If the core has a small pair, the
  conditional theorem applies; if not, the no-small-pair problem is
  open.

## 4. Consequence

The `z=0` case does not introduce a new phenomenon.  It reduces to the
**same** problems:

- a nonzero small pair at a smaller `n` (note 29/30), or
- a zero-pair-free tuple with no small pair, which is the open
  no-small-pair case (notes 17/18).

So the `n≥6`, `z=0` gap is not a separate combinatorial case; it is a
descent to the no-small-pair core.  A proof of the no-small-pair case
would close it; conversely, a counterexample to the no-small-pair case
would also show that the `z=0` descent cannot be completed.
