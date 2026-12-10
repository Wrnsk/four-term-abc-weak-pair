# The `n = 5` zero-pair case

The universal reduction of note 29 needs a nonzero small pair sum.
This note examines the remaining `n=5` case `z=0`.  It does **not**
close it: the naive application of Theorem 2.2 to the remaining triple
is vacuous, and a valid reduction needs a new auxiliary-radical
estimate.

## 1. Setup

Let `x_1, ..., x_5` be pairwise coprime nonzero integers with

```
x_1 + ... + x_5 = 0,        H = max |x_i| ≥ 2.
```

Suppose the small pair has zero sum, say `x_4+x_5=0`.  Pairwise
coprimality forces

```
{x_4, x_5} = {1, -1}.
```

The other three terms satisfy

```
x_1 + x_2 + x_3 = 0.
```

They are pairwise coprime; let `a = min |x_k|`, `c = max |x_k| = H`.

## 2. The naive application is vacuous

Theorem 2.2 applied to the remaining triple gives

```
log(c/a) / log_2^*(c)  ≤  exp( κ F(R_3) ),
R_3 = rad(x_1 x_2 x_3) ≤ R.                                  (32.1)
```

Here `R_3` is an upper bound for the theorem radical `rad(bc)` (the
product of the two largest terms); `F` is nondecreasing, so the
replacement is safe.  This bounds the **ratio** `c/a`, not `c` itself.  In the balanced case
`a ≈ c/2`, the left side is `≈ log 2 / log_2^*(c)`, and (32.1) is
automatic; it gives no bound on `H`.  Concretely,
`(29,-13,-16,1,-1)` is pairwise coprime, `H=29`, and the remaining
triple is balanced.

So the naive `n=5`, `z=0` argument does **not** prove
`log H ≤ exp(C F(R))`.

## 3. A valid reduction to a new radical estimate

Use the zero pair as the small term.  The triple

```
1,  c,  -(c+1)
```

sums to zero and is pairwise coprime (`gcd(c,c+1)=1`).  Theorem 2.2
gives

```
log(c+1) / log_2^*(c+1)  ≤  exp( κ F(R_bc) ),
R_bc = rad(c(c+1)).                                          (32.2)
```

After the `log_2^*` absorption,

```
log H ≤ exp(C F(rad(H(H+1)))).                               (32.3)
```

Thus the `n=5`, `z=0` case would follow from the auxiliary-radical
estimate

```
(H1_0)    rad(H(H±1)) ≤ C R       (linear; false, note 42),
(H1_0_2)  rad(H(H±1)) ≤ C R^2     (quadratic, open).
```

On the extremal family `(1,-1,H,-2^a,-3^b)` with
`|2^a-3^b|>T(H)`, one has `R=6 rad(H)` and
`Q_0=rad(H+1)/(36 rad(H))`; so `H1_0_2` is another uniform
radical-ratio (URC-type) bound, not a routine auxiliary estimate.
See `notes/50_z0_is_another_URC.md`.

Note 35's family `(1,-1,2^k+1,-1,-2^k)` is a partition artifact: it
has the nonzero small pair `(2^k+1,-2^k)` containing `H`, so the
reduction uses that pair and the ratio is `1`.  Linear H1_0 is
**false** for a different, valid family: `(1,-1,H,-2^a,-3^b)`,
`H=2^a+3^b`, has **only** the zero pair and `H` off all pairs;
`R_bc^+/R = rad(2^a+3^b+1)/6` is unbounded by Evertse's `S`-unit
theorem (note 42).  `Q=R_bc/R²` is `≈86.8` (note 61); a finite `Q` does not
refute the existential constant, and `K` can exceed `2` (it is `2.14`
at the H1_0 record).  So quadratic H1_0_2 is not refuted and is
sufficient (note 39).

## 4. Consequence

- `n=5`, `z=0` is **not** closed by Theorem 2.2 alone.
- Linear H1_0 is **false** (note 42); the quadratic H1_0_2 is
  **open** and sufficient (note 39).
- The case remains **open**; it reduces to H1_0_2 or requires a
  different argument (no-small-pair / full abc-type input).
- The `n≥6`, `z=0` case descends to the no-small-pair core (note 33)
  and is at least as hard as the no-small-pair problem.
