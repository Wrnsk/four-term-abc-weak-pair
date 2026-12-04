# A general reduction for `n ≥ 5` with a nonzero small pair sum

Notes 24/28 treated `|J| = 3` and `|J| = 4` separately.  In fact the
same small-singleton triple works whenever the small pair has a
**nonzero** sum, whichever side contains `H`.

The case of a zero small pair sum (`z = 0`, e.g. the pair `{1,−1}`) is
**not** covered; it is a separate open case (see §4).  The earlier
notes 05/06/20/24 all exclude `z = 0` for this reason.

## 1. Setup

Let `H = max_i |x_i| ≥ 2`, attained at an index in one of the two
sides.  The weakened condition supplies a small pair; assume its sum
is **nonzero**.  Choose the partition so that either `M` is that pair
(if `H` is outside it) or `M` is its complement (if `H` is inside it).
In both cases

```
z := Σ_{i∈M} x_i  ≠ 0
```

is, up to sign, the small pair sum, so `0 < |z| ≤ T(H)`.  Let `L` be
the other side, containing the maximal element.  Since the total sum
is zero,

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

- `H` on the complement of the small pair: `L` is the complement,
  `z` is the small pair sum, `w` is the sum of the other terms in `L`;
- `H` on the small pair: `L` is the pair, `M` its complement, `z` is
  the complement sum (the pair sum up to sign), and `w` is the other
  element of the pair.

In the second orientation `w` is an original term, so `R_bc≤R`; this
is the note 06/28 small-pair subcase.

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

For `H ≥ 2|z|` (which holds for large `H`, since `|z|≤T(H)<H/2`;
small `H` is compact), `|w|=|a+z| ≥ H-|z| > |z|`, so `z'` is the
smallest of the three terms.  The largest is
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
`c' ≤ 2H/d` and the `log_2^*` absorption of note 14/15 (with the
standing hypothesis `log D(H) = o(log log H)` or `D ≡ 1`),

```
log H ≤ exp(C F(R_bc))                                       (29.4)
```

for a constant `C` depending on `κ, τ, α` and the rate of `D`.

## 3. Consequence

For every `n ≥ 5` tuple with a **nonzero** small pair sum, the case
reduces to the single **quadratic** radical estimate

```
R_bc^+ := rad(a(a+z)) ≤ C R²,                                  (29.5)
```

the `F(C R²)` comparison being proved in note 39.  The linear form
`R_bc^+≤C R` is not refuted, but it only has a large lower bound
(note 37), so note 30 uses (29.5).  There is no separate `|J|` case in
this regime.

- If `H` is on the small pair, `R_bc = rad(aw) | R`, so `C = 1`
  suffices; this is the note 06/28 small-pair subcase.
- If `H` is off the small pair, `a+z = -(sum of the other terms in
  L)` is auxiliary, and `R_bc^+` may exceed `R`.

## 4. The `z = 0` case is not covered

If the only small pair has sum `0`, then `z=0`, `d=|a|`, and the
divided triple has a zero term.  Theorem 2.2 cannot be applied to this
triple, and the reduction gives nothing.

For `n=5`, the remaining three terms form a coprime triple, but the
naive Theorem 2.2 application bounds only the ratio `c/a`, not `H`;
it is vacuous in the balanced case.  Using the zero pair as the small
term leads to the auxiliary estimate `rad(H(H±1))≤CR` (H1_0), which
is **not refuted** (note 38 gives only the lower bound
`1.86·10^8`); the quadratic H1_0_2 is open and sufficient (note 39),
so the case is open (note 32).  For `n≥6`,
note 33 shows that `z=0` with no other nonzero small pair descends to
a **subproblem** of the open no-small-pair core (one-way), not a new
solved case.
So `z=0` is an open gap, not a covered case.

The radical `R_bc^+` contains the auxiliary sum
`a+z = -(sum of the other terms on the large side)`; controlling it is
the same `S`-unit-type problem as notes 19/26.
