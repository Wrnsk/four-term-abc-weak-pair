# Why general `(α,D)` does not propagate to `n=5`

## What is formalized

The uniform conditional triple bound is now formalized for general
`0≤α≤1` and a budgeted `D`:

```
log D(u) ≤ (τ−η) log log u.
```

See `lean/FourTermABC/ConditionalTripleAlphaD.lean`.

This is the analytic core of the `n=4`/triple reduction.

## Where `n=5` differs

The `n=5` chain uses the `(W)`-transfer

```
W_of_small_pair_of_monotone
```

for the specific scale

```
G(u) = u / exp((log u)^τ sqrt(log₂*u)).
```

For general `α,D` the scale would be

```
G_{α,D}(u) = u / exp( ((log u)^τ (log₂*u)^α) / D(u) ).
```

## The obstruction

Write `E(u) = (log u)^τ (log₂*u)^α / D(u)`.  Then

```
G' = exp(-E) (1 - u E'),
u E' = u * d/du [ (log u)^τ (log₂*u)^α / D(u) ].
```

The derivative involves `D'(u)/D(u)`.  The budget

```
log D(u) ≤ (τ−η) log log u
```

controls the **size** of `D`, not its derivative or oscillation.  A
function `D` can satisfy the budget and oscillate wildly: at a spike,
`E` drops and `G` jumps up, so `G` is not monotone.

Therefore general `(α,D)` does **not** propagate to `n=5` from the
budget alone.  One needs an extra regularity hypothesis, e.g.

- `D` nondecreasing, or
- `|D'/D|` bounded, or
- `D` slowly varying.

## Consequence

The general `(α,D)` triple bound is a natural endpoint of the formal
project.  Extending `n=5` to `(α,D)` is a separate analytic project
with additional hypotheses on `D`, not a mechanical propagation.
