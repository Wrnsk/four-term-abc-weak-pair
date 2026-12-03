# The conditional `n ≥ 5` theorem

Notes 19–29 reduce the `n ≥ 5` case to a single radical estimate.  This
note states the resulting **conditional theorem**: assuming Theorem 2.2
and the uniform radical estimate, the weakened `abcd` condition holds
for every `n ≥ 5`.

It is a consolidation, not a new proof of the radical estimate.

## 1. Setup

Let `x_1, ..., x_n` be pairwise coprime nonzero integers, `n ≥ 5`,

```
x_1 + ... + x_n = 0,        H = max_i |x_i|,
```

and suppose the weakened pair condition holds: for every pair `i,j`
there is a pair sum `|x_i+x_j| ≤ T(H)`, where

```
T(H) = H / exp( (log H)^τ (log_2^* H)^α / D(H) ).
```

Let `L` be the side containing a maximal element `a` (`|a|=H`), `M`
the other side, and

```
z := Σ_{i∈M} x_i,        |z| ≤ T(H),
w := Σ_{i∈L, i≠a} x_i = -a - z.
```

Then `z + a + w = 0` and `|z|` is small (note 29).

## 2. The universal triple

Let `d = gcd(z,a)` and divide by `d`:

```
z' + a' + w' = 0.
```

The divided triple is pairwise coprime (note 29, §2), the smallest
term is `|z'| ≤ |z|`, and the largest is `c'` with

```
H/d ≤ c' ≤ 2H/d.
```

Theorem 2.2 gives

```
log(c'/|z'|) / log_2^*(c')  ≤  exp( κ F(R_bc) ),
R_bc := rad(a'·w') ≤ rad(a(a+z)).                             (30.1)
```

Since `c'/|z'| ≥ H/|z|`, and `|z| ≤ T(H)`, the elementary absorption
of note 04, Steps 3–4 yields

```
log H ≤ exp( C_0 F(R_bc) )                                    (30.2)
```

for a constant `C_0` depending only on `κ, τ, α`.

## 3. The two remaining hypotheses

**(H1) Uniform radical estimate.**  There is a constant `C` such that
for every tuple as above,

```
R_bc = rad(a(a+z)) ≤ C R,        R = rad(x_1 · ... · x_n),    (30.3)
```

or the weaker

```
R_bc ≤ R^{1+o(1)}.                                            (30.4)
```

**(H2) Comparison.**  For the constant form, there is `C_1 = C_1(C)`
with

```
F(C R) ≤ C_1 F(R)        (R ≥ 2).                             (30.5)
```

For the `o(1)` form (30.4), `F(R_bc) ≤ (1+o(1)) F(R)` and (30.5) is
not needed.

## 4. Conditional theorem

**Theorem (conditional on Theorem 2.2, (H1), (H2)).**  Under the
hypotheses of §1, there is a constant `C_2` such that

```
log H ≤ exp( C_2 F(R) ).                                      (30.6)
```

Consequently `H` satisfies the weakened `abcd` bound in terms of
`R`.

**Proof.**  By (30.2), `log H ≤ exp(C_0 F(R_bc))`.  Under (30.3),
`R_bc≤CR`, and (30.5) gives `F(R_bc)≤F(CR)≤C_1(C)F(R)`, hence
(30.6) with `C_2=C_0C_1`.  Under (30.4), `F(R_bc)≤(1+o(1))F(R)`, and
(30.6) follows with `C_2=C_0(1+o(1))`.  ∎

## 5. What is proved and what is not

- **Proved/formalized:** the zero-sum triple, the division by `d`, the
  radical divisibility, the Lean `n=5` reduction, and the universal
  reduction of note 29 (on paper).
- **Theorem 2.2:** the only unproved Lean axiom; a deep theorem of
  Pasten–Sepúlveda-Manso (Matveev).
- **(H1):** the uniform radical estimate.  This is the S-unit-type
  problem of notes 19/26; the numerical data give `C≥153.374`.
- **(H2):** the compactness comparison; a separate analytic input.
- The combinatorial part for `n≥5` is complete: there is no separate
  `|J|=2,3,4,5,...` case (note 29).  The small-pair subcases
  `|J|=2` and `|J|=4` are stronger, with `R_bc≤R` (notes 06/28).

The theorem is conditional; it does not prove `(H1)`.  It shows that
after Theorem 2.2 the entire remaining gap is the uniform radical
estimate (plus the comparison).
