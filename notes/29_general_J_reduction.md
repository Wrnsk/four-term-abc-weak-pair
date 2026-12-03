# A general reduction for every `n ≥ 5`

Notes 24/28 treated `|J| = 3` and `|J| = 4` separately.  In fact the
same small-singleton triple works for **every** `n ≥ 5`, whichever side
contains `H`.  The only remaining input is the radical estimate, not a
combinatorial case.

## 1. Setup

Let `H = max_i |x_i|`, attained at an index in one of the two sides.
Let `L` be the side containing that maximal element and `M` the other
side; put

```
z := Σ_{i∈M} x_i,        |z| small,
```

which is small by the ambient `abcd` condition.  Since the total sum is
zero,

```
Σ_{i∈L} x_i = -z.
```

Choose `a ∈ L` with `|a| = H` and put

```
w := Σ_{i∈L, i≠a} x_i = -a - z.
```

Then

```
z + a + w = 0,        w = -(a+z).                            (29.1)
```

The term `z` is small; `a` has size `H`; `w` has size
`|w| ≤ H + |z| ≤ 2H`.

This covers both orientations:

- `H` on `J`: `L = J`, `M = I`, `z = Σ_I x_i`, `w = Σ(J\{a})`;
- `H` on `I`: `L = I`, `M = J`, `z = Σ_J x_j`, `w = Σ(I\{a})`.

## 2. The divided triple

Let `d = gcd(z,a)` and divide (29.1) by `d`:

```
z' + a' + w' = 0,     z'=z/d,  a'=a/d,  w'=w/d.
```

The three divided terms are pairwise coprime:

```
gcd(z',a')=1,
gcd(z',w')=gcd(z,a+z)/d=gcd(z,a)/d=1,
gcd(a',w')=gcd(a,a+z)/d=gcd(a,z)/d=1.
```

The smallest absolute value is at most `|z'| ≤ |z|`, and the largest is
`c' = max(|a'|,|w'|)`, with

```
H/d ≤ c' ≤ 2H/d.                                             (29.2)
```

So Theorem 2.2 applies with small term `|z'|`, and its radical is

```
R_bc = rad(a' · w'),
```

which divides `rad(a·w) = rad(a(a+z))`.  Hence

```
log(c'/|z'|) / log_2^*(c')  ≤  exp( κ F(R_bc) ),
R_bc = rad(a'·w') ≤ rad(a(a+z)).                             (29.3)
```

Since `c' ≥ H/d` and `|z'| = |z|/d`, we have `c'/|z'| ≥ H/|z|`; using
`c' ≤ 2H/d` and the `log_2^*` absorption of note 04, Steps 3–4,

```
log H ≤ exp(C F(R_bc))                                       (29.4)
```

for a constant `C`.

## 3. Consequence

For every `n ≥ 5`, the case reduces to the single radical estimate

```
R_bc = rad(a(a+z)) ≤ C R      (or R_bc ≤ R^{1+o(1)}),        (29.5)
```

plus the `F(C R)` comparison and `|z| ≤ H^{1-η}`.  There is **no**
separate `|J| = 2`, `|J| = 3`, `|J| = 4`, or `|J| ≥ 5` combinatorial
case.

- `H` on `J`: this is the general form of notes 06/24/28.
- `H` on `I`: this is the form of note 19, with `z` the complementary
  sum.
- If a small pair exists (`|J| = 2`), note 06 gives an **unconditional**
  bound and is stronger than (29.5); it is a subcase, not a separate
  combinatorial branch.

The radical `R_bc = rad(a(a+z))` contains the auxiliary sum
`a+z = -(sum of the other terms on the large side)`; it may exceed `R`,
and controlling it is the same `S`-unit-type problem as notes 19/26.
The combinatorial map for `n ≥ 5` is complete.
