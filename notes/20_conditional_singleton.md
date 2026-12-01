# A conditional small-singleton lemma

Note 19 showed that the small-singleton reduction changes the radical
from `R` to `R'' = rad(z·x_1·(x_1-z))`, and that `x_1-z` can contain
new primes.  This note states exactly what the reduction gives **under
an extra radical hypothesis**, so that the dependency is explicit.

It is a conditional result: it does not close the `H`-on-`I` case, it
identifies the missing estimate.

## 1. Setup

Let `x_1, ..., x_5` be pairwise coprime nonzero integers with

```
x_1 + ... + x_5 = 0,        H = max_i |x_i|,
```

and suppose `H` is attained on `I = {1,2,3}`:

```
z := x_1 + x_2 + x_3 = -(x_4 + x_5),        |z| small.
```

Assume, for the orientation in which `x_1 = H > 0` and `x_2 + x_3 < 0`,

```
a := |z|,    b := |x_2 + x_3|,    c := H,
a + b = c.
```

Assume also `gcd(z, x_1) = 1`; then `gcd(z, x_2+x_3) = 1` as well,
because `x_2+x_3 = z - x_1`, and `gcd(x_1, x_2+x_3) = gcd(x_1, -z) = 1`.
So the triple

```
-z,   x_1,   x_2 + x_3
```

is pairwise coprime.

Write

```
R  = rad(x_1 x_2 x_3 x_4 x_5),
R'' = rad(z · x_1 · (x_1 - z)).
```

## 2. The conditional lemma

**Lemma.**  Suppose `|z| ≤ H^{1-η}` for some fixed `η > 0`, and suppose
there is a constant `C` with

```
R'' ≤ C R.                                                (H1)
```

Then there is a constant `C_1` (depending on `η`, `C`, and the
constants of Theorem 2.2) such that

```
log H  ≤  exp( C_1 F(R) ).                                (20.1)
```

If instead `R'' ≤ R^{1+o(1)}`, then (20.1) holds with `C_1` replaced by
`2κ` for large `R`, where `κ` is the constant of Theorem 2.2.

## 3. Proof

Apply Theorem 2.2 to the triple `(a, b, c) = (|z|, |x_2+x_3|, H)`.
The triple is pairwise coprime, `a + b = c`, and `a ≤ c^{1-η}` by
hypothesis.  Hence

```
log H  ≤  exp( κ F(R'') )                                 (20.2)
```

for the constant `κ` of Theorem 2.2.

If Theorem 2.2 is stated in the `log(c/a)` form rather than the
`log c` form, the same conclusion follows: `log a ≤ (1-η) log H`, so

```
log H  =  log a + log(H/a)
       ≤  (1-η) log H + exp( κ F(R'') ),
```

hence `η log H ≤ exp(κ F(R''))` and `log H ≤ (1/η) exp(κ F(R''))`.
The factor `1/η` is absorbed into the constant.

Now use (H1).  The function `F(u) = (log_3^* u / log_2^* u) · log u` is
increasing for `u ≥ 2`, and for fixed `C`,

```
F(C R) = F(R) + O_C(1)                                    (20.3)
```

because the iterated logarithms change by `o(1)` and `log(CR) =
log R + O(1)`.  Therefore

```
exp( κ F(R'') )  ≤  exp( κ F(R) + O_C(1) )
                 =  O_C(1) · exp( κ F(R) ).
```

Absorbing `O_C(1)` into the exponent (e.g. `exp(κF)+O(1) ≤
exp((κ+1)F)` for `F ≥ 0`) gives (20.1) with `C_1 = κ + 1` (or any
larger constant).

If `R'' ≤ R^{1+o(1)}`, then `F(R'') ≤ (1+o(1)) F(R) + O(1)`, and
(20.2) gives `log H ≤ exp((1+o(1))κF(R)) ≤ exp(2κF(R))` for large `R`.

## 4. What is missing

Hypothesis (H1) is exactly the radical estimate that note 19 could not
prove.  Numerically, `R''/R` stays bounded on the two families of notes
17/18 up to `2·10^5` (max `≈ 6.88` and `≈ 5.20`, no growth), but a
uniform bound is a number-theoretic question about smooth consecutive
numbers (an `S`-unit condition), not a combinatorial one.

Without (H1), (20.2) is still a valid bound, but in terms of `R''`
rather than `R`; if `R''` is much larger than `R`, it does not imply the
desired `log H ≪_ε R^ε`.

## 5. Scope

- This is **not** a proof of the `H`-on-`I` case.  It is a conditional
  reduction: the case would follow from a uniform radical estimate
  `R'' ≤ C R` (or `R'' ≤ R^{1+o(1)}`) for the relevant tuples.
- It makes precise what a small-singleton lemma would need, and it
  separates the combinatorial part (done here) from the number-theoretic
  part (the radical estimate).
- The same shape applies to the `|J| ≥ 3` family of note 18, with the
  roles of `z` and the complementary sum interchanged.
