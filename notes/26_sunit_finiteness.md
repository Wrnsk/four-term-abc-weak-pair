# S-unit finiteness for `x²+2 = S-smooth`

This note places the square examples of notes 19/25 in the standard
`S`-unit framework.  It does **not** prove a new deep theorem; it
records what follows from the classical finiteness of `S`-unit
equations, and why a **uniform** constant does not follow.

## 1. The equation

Let `S` be a finite set of primes, and consider

```
x² + 2 = y,        y S-smooth,        x > 0.                  (26.1)
```

In the ring of integers `O_K` of `K = Q(√−2)` (a UFD),

```
x² + 2 = (x + √−2)(x − √−2).                                 (26.2)
```

If `x` is odd, the two factors are coprime up to units, and since their
product is `S`-smooth, each factor is an `S`-unit of `K`:

```
x + √−2 ∈ O_K[S^{-1}]^*.                                      (26.3)
```

If `x` is even, write `x = 2x'`; then `x²+2 = 2(2x'^2+1)`, and the
same analysis applies after adjoining `2` to `S` (and handling the
factor `2`).  In both cases (26.1) reduces to an **`S`-unit equation**
in `K`.

## 2. Finiteness (standard)

The classical theorem of Evertse (and earlier work of Siegel, Mahler,
Lang) says that for a fixed number field `K` and a fixed finite `S`,
the equation

```
u + v = 1,        u, v ∈ O_K[S^{-1}]^*
```

has only finitely many solutions.  Equivalently, the `S`-unit
equation in `K` has finitely many solutions.  Consequently:

**Theorem (standard, cited).**  For every finite `S`, the equation
`x²+2 = y` with `y` `S`-smooth has only finitely many integer
solutions `x`.

The proof is not elementary: it uses the `S`-unit finiteness theorem
(equivalently, finiteness of solutions of Thue–Mahler equations), and
effective versions use Baker's theory of linear forms in logarithms.

## 3. Consequence for the radical ratio

For the square family-B tuples `a=x²`, `H=2x²+3`,

```
R''/R = rad(2(x²+1)) / (rad(x) · rad(x²+2)).                 (26.4)
```

Assume `x` and `x²+2` are both `S`-smooth.  Then the denominator is at
most the product of the primes in `S`, while the numerator is at most
`2(x²+1)`.  By the theorem, `x` is bounded in terms of `S`; hence:

**Corollary.**  For every fixed finite `S` there is a constant
`C(S)` such that

```
R''/R ≤ C(S)
```

for all square family-B solutions with `x` and `x²+2` both
`S`-smooth.

This is a genuine bound, but it depends on `S`.  It is exactly the
kind of input that the conditional lemmas of notes 20/24 use, with a
constant that is **not uniform**.

## 4. Why the uniform constant does not follow

The numerical records of note 19 show that `C(S)` grows with `S`:

```
S = {2,3,17,41}:        max ratio 153.374   (x = 2695),
S up to 61, x ≤ 3·10^9: same 10 square hits, max 153.374.
```

The first line is a complete list for that `S` up to `10^16`; the
second is a complete square search in the deterministic 64-bit range.
Neither proves that `C(S)` is unbounded, but the data give no reason to
expect a uniform `C`.

A **uniform** bound `R'' ≤ C R` (with `C` independent of `S`) would
require a uniform effective `S`-unit bound as `S` varies, which is not
available from the classical theory.  This is the precise
number-theoretic gap behind the small-singleton route.

## 5. Effective bounds and the computational list

Effective versions of the `S`-unit theorem (Baker, Bugeaud, Győry)
give computable — but enormous — bounds for `x` in terms of `S`.  With
such a bound, the list for a fixed `S` could in principle be certified
by a finite computation.

The list in note 25 (`S={2,3,17,41}`, `x²+2 ≤ 10^16`, 14 solutions) is
a **partial** verification: it is complete in that range, not a proof
that no larger solution exists.  An exhaustive proof would require the
effective `S`-unit bound and a larger computation.

## 6. Summary

- Fixed `S`: finitely many solutions; a constant `C(S)` exists
  (standard `S`-unit theory).
- The numerical records show `C(S)` grows; no uniform `C` follows.
- A uniform `R'' ≤ C R`, or the weaker `R'' ≤ R^{1+o(1)}`, is a
  separate deep problem about uniform `S`-unit bounds.
- The small-singleton route is therefore conditional on exactly this
  number-theoretic input; the combinatorics is complete.
