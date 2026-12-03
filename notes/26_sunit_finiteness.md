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
u := x + √−2 ∈ O_K[S^{-1}]^*,     ū = x − √−2 ∈ O_K[S^{-1}]^*.   (26.3)
```

Being an `S`-unit alone does not give finiteness (there are infinitely
many `S`-units); the extra ingredient is the **difference equation**

```
u − ū = 2√−2,                                                  (26.4)
```

a linear equation in `S`-units with fixed coefficients.  Enlarge `S`
by the finitely many primes dividing `2√−2` (a fixed finite set) and
set

```
U := u/(2√−2),      V := −ū/(2√−2).
```

Then `U` and `V` are `S'`-units and `U+V=1`, the standard `S`-unit
equation; the finiteness theorem applies to it directly.

If `x` is even, write `x = 2x'`; then `x²+2 = 2(2x'^2+1)`, and the
same analysis applies to `2x'^2+1` after adjoining `2` to `S` (and
handling the factor `2`); this is a minor variant, not used for the
square records (`x=2695` is odd).  In both cases (26.1) reduces to an
**`S`-unit equation** in `K`.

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

For the square family-B tuples `a=x²`, `H=2x²+3`, `z=-1`, so the
theorem radical and `R''` coincide:

```
R_bc/R = rad(2(x²+1)) / (rad(x) · rad(x²+2)).                 (26.5)
```

Assume `x` and `x²+2` are both `S`-smooth.  By the theorem, `x` is
bounded in terms of `S`; hence `2(x²+1)` is bounded, while the
denominator is at least `1`.  Therefore:

**Corollary.**  For every fixed finite `S` there is a constant
`C(S)` such that

```
R_bc/R ≤ C(S)
```

for all square family-B solutions with `x` and `x²+2` both
`S`-smooth.

This is a genuine bound, but it depends on `S`.  It is a bound of the
same **type** as the input used by the conditional lemmas of notes
20/24, but those lemmas need a constant **uniform** in the tuple, not a
function `C(S)` varying with the prime set.

## 4. Why the uniform constant does not follow

The numerical data do **not** show that `C(S)` grows for the square
family: the family-B square record is `153.374` both for the smaller
and for the larger smooth sets considered (`S≤53`/`S≤61`), i.e. a
plateau, not growth.  The growth `3.438 → 8.678 → 29.145` is family A,
a different family and a different radical.

Neither the family-A growth nor the family-B plateau proves that
`C(S)` is unbounded.  A **uniform** bound `R_bc ≤ C R` (with `C`
independent of `S`) would require a uniform effective `S`-unit bound
as `S` varies, which is not available from the classical theory.  This
is the precise number-theoretic gap behind the small-singleton route.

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
- The family-B square data show a plateau at `153.374`; the family-A
  data show growth, but neither proves `C(S)` is unbounded.
- A uniform `R_bc ≤ C R`, or the weaker `R_bc ≤ R^{1+o(1)}`, is a
  separate deep problem about uniform `S`-unit bounds.
- The small-singleton route is conditional on this number-theoretic
  input.  The combinatorial reductions are complete for `n≥5` with a
  **nonzero** small pair (notes 28/29); the remaining inputs are the
  radical estimate and the `z=0` case (notes 32/33).
