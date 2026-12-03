# A general reduction for every `|J| ≥ 3`

Notes 24/28 treated `|J| = 3` and `|J| = 4` separately.  In fact the
same small-singleton triple works for **every** `|J| ≥ 3`; the only
remaining input is the radical estimate, not a combinatorial case.

## 1. Setup

Let `J` be the set of large terms, `|J| = m ≥ 3`, `I` its complement,
and

```
z := Σ_{i∈I} x_i = -Σ_{j∈J} x_j,        |z| small,
H := max_i |x_i| attained on J.
```

Choose `a ∈ J` with `|a| = H` and put

```
w := Σ_{j∈J, j≠a} x_j = -a - z.
```

Then

```
z + a + w = 0,        w = -(a+z).                            (29.1)
```

The term `z` is small; the other two terms are `a` (size `H`) and `w`
(size `≤ H + |z| ≤ 2H`).

## 2. The divided triple

Let `d = gcd(z,a)`.  Divide (29.1) by `d`:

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

Using `H/d ≤ c' ≤ 2H/d` and `|z'| ≤ |z|`, this gives

```
log(H/|z|) ≤ O(1) + log_2^*(H) · exp( κ F(R_bc) ),           (29.4)
```

and after the `log_2^*` absorption of note 04, Steps 3–4,

```
log H ≤ exp(C F(R_bc))                                       (29.5)
```

for a constant `C`.

## 3. Consequence

For every `|J| ≥ 3`, the case reduces to the single radical estimate

```
R_bc = rad(a(a+z)) ≤ C R        (or R_bc ≤ R^{1+o(1)}),      (29.6)
```

plus the `F(C R)` comparison and `|z| ≤ H^{1-η}`.  There is **no**
separate `|J| = 3`, `|J| = 4`, or `|J| ≥ 5` combinatorial case.

- `|J| = 3`: `w = b+c`, this is note 24.
- `|J| = 4`: this is the complement reduction of note 28; if a pair
  containing `H` has small sum, the stronger `R_bc = rad(ab) ≤ R`
  applies (note 28).
- `|J| = 2`: this is note 06, not covered by the triple (the
  complementary sum has two terms and is the small pair).

The radical `R_bc = rad(a(a+z))` contains the auxiliary sum
`a+z = -(sum of the other J-terms)`; it may exceed `R`, and controlling
it is the same `S`-unit-type problem as notes 19/26.  The combinatorial
map for `n ≥ 5` is complete.
