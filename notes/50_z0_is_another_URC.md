# The `z=0` case is another uniform radical-ratio problem

This note records that `H1_0_2` is not a mild auxiliary estimate: on
the extremal family it is exactly a URC-type bound for consecutive
numbers.

## 1. The extremal family

Take `a,b` with `|2^a-3^b| > T(H)` (for instance `(a,b)=(40,22)`),
and

```
(1, -1, H, -2^a, -3^b),        H = 2^a + 3^b.
```

Then the only small pair is the zero pair `{1,-1}`; `H` is off every
pair.  (If `2^a` and `3^b` are too close, the nonzero pair
`(2^a,-3^b)` can also be small, and the tuple is not a `z=0` example.)
The five-term radical is

```
R = rad(H·2^a·3^b) = 6·rad(H).
```

The remaining triple is `H - 2^a - 3^b = 0`, so the theorem radical is

```
R_bc = rad(H(H+1)).
```

For this family,

```
Q_0 := R_bc / R^2 = rad(H(H+1)) / (36 rad(H)^2)
     = rad(H+1) / (36 rad(H)).
```

Thus `H1_0_2` (`R_bc ≤ C R²`) implies, on this family,

```
rad(2^a+3^b+1) ≤ 36C · rad(2^a+3^b).                       (50.1)
```

## 2. Linear H1_0 is false

If `rad(2^a+3^b+1)` were bounded, then for a fixed finite `S` the
equation `2^a+3^b+1 = N` would be an `S`-unit equation; Evertse gives
only finitely many solutions. Hence

```
rad(2^a+3^b+1) → ∞,
```

so the **linear** estimate `R_bc ≤ C R` is false (note 42).

Equivalently, `Q_0` is unbounded along a sequence; the quadratic
`H1_0_2` is exactly the assertion that `Q_0` stays bounded.

## 3. What this means

- `H1_0_2` is not a combinatorial or fixed-`S` statement; it is a
  uniform radical-ratio bound for consecutive integers of the special
  form `2^a+3^b` and `2^a+3^b+1`.
- It is the same **anti-squarefree** wall as URC: if `2^a+3^b+1` is
  squarefree and `2^a+3^b` is powerful, then `Q_0` is large.
- The computed record is `Q_0 ≈ 86.8` at `(a,b)=(98,64)` (note 61),
  still smaller than the URC record `4335`, but a finite record proves
  nothing.
- A random model suggests `Q_0` is unbounded, hence `H1_0_2` is
  likely false; this is not proved.

## 4. Consequence for the project

The `z=0`, `n=5` case is not a softer target than the nonzero-pair
case.  It reduces to another URC-type uniform radical-ratio problem,
with the same squarefree-values obstruction.  A proof of `H1_0_2`
would be a major result; a disproof would require an infinite family
with large `rad(H+1)` and powerful `H`, which is open.

For the conditional theorem, `H1_0_2` should be stated as a separate
explicit hypothesis, not treated as a routine auxiliary estimate.
