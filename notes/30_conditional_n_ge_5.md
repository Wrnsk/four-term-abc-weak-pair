# The conditional `n ≥ 5` theorem (nonzero small pair)

Notes 19–29 reduce the `n ≥ 5` case to a single radical estimate,
**provided the small pair has a nonzero sum**.  This note states the
resulting conditional theorem.

A naive choice of partition can produce huge ratios, but the examples
`(1,1,2^m,-1,-(2^m+1))` and `(1,-1,2^k+1,-1,-2^k)` have a **nonzero
small pair containing `H`**; the reduction uses that pair and gives
`R_bc≤R` (notes 35/36).  They do **not** refute H1 or H1_0.  Both
estimates remain **open** for the cases where `H` is off every small
pair (and, for H1_0, the only small pair is zero).

The `z=0` case is not covered: for `n=5` it reduces to H1_0 or is open
(note 32); for `n≥6` it descends to a subproblem of the open
no-small-pair core (note 33).

It is a consolidation, not a new proof of the radical estimate.

## 1. Setup

Let `x_1, ..., x_n` be pairwise coprime nonzero integers, `n ≥ 5`,
`H = max_i |x_i| ≥ 2`, and suppose the weakened pair condition: there
exist `i<j` with

```
0 < |x_i + x_j| ≤ T(H),
T(H) = H / exp( (log H)^τ (log_2^* H)^α / D(H) ),
```

where `log D(H) = o(log log H)` (or `D ≡ 1`).

Choose the partition as in note 29: `M` is the small pair if `H` is
outside it, and its complement if `H` is inside it.  Let `L` be the
other side, containing a maximal element `a` (`|a|=H`), and

```
z := Σ_{i∈M} x_i  ≠ 0,       0 < |z| ≤ T(H),
w := Σ_{i∈L, i≠a} x_i = -a - z.
```

Then `z + a + w = 0` (note 29).

## 2. The universal triple

Let `d = gcd(z,a)` and divide by `d`:

```
z' + a' + w' = 0.
```

The divided triple is pairwise coprime (note 29, §2).  For large `H`
(`|z|≤H/2`) `z'` is the smallest term; small `H` is compact.  The
largest term is `c'` with

```
H/d ≤ c' ≤ 2H/d.
```

Theorem 2.2 gives

```
log(c'/|z'|) / log_2^*(c')  ≤  exp( κ F(R_bc) ),
R_bc := rad(a'·w') ≤ rad(a(a+z)) =: R_bc^+.                 (30.1)
```

Since `c'/|z'| ≥ H/|z|`, and `|z| ≤ T(H)`, the absorption of notes
14/15 (with `log D = o(log log H)`) yields

```
log H ≤ exp( C_0 F(R_bc) )                                    (30.2)
```

for a constant `C_0` depending on `κ, τ, α` and the rate of `D`.

## 3. The remaining hypothesis

**(H1) Uniform radical estimate.**  There is a constant `C` such that
for every tuple as above (with a chosen nonzero small pair),

```
R_bc^+ = rad(a(a+z)) ≤ C R,        R = rad(x_1 · ... · x_n),  (30.3)
```

or the weaker: for every `ε>0`, `R_bc^+ ≤ R^{1+ε}`.  In the orientation
where `H` is on the small pair, `R_bc = rad(aw) | R`, so `C=1` works;
(H1) is only needed when `H` is off the small pair.

A naive partition of the family `(1,1,2^m,-1,-(2^m+1))` gives
`rad(2^m+3)/2`, but `H` is on the small pair `(2^m,-(2^m+1))` with sum
`-1`; the reduction uses that pair and gives `R_bc≤R` (note 36).  So
this is not a counterexample; H1 remains **open**.

**Comparison (proved).**  Note 34 proves that for every `C ≥ 1` there
is `C_1 = C_1(C)` with

```
F(C R) ≤ C_1 F(R)        (R ≥ 2).                             (30.4)
```

So the former (H2) is no longer a hypothesis.  For the `R^{1+ε}`
form, for `R ≥ R_0(ε)` one has `F(R^{1+ε}) ≤ (1+ε)F(R)`; the compact
range `R < R_0(ε)` is absorbed into the constant.  Thus (30.4) is not
needed in this form.

## 4. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1)).**  Under the
hypotheses of §1 (in particular a **nonzero** small pair sum), there is
a constant `C_2` such that

```
log H ≤ exp( C_2 F(R) ).                                      (30.5)
```

**Proof.**  By (30.2), `log H ≤ exp(C_0 F(R_bc))`.  Under (30.3),
`R_bc≤R_bc^+≤CR`; `F` is nondecreasing (note 34, §1.1), and the
comparison of note 34 gives
`F(R_bc)≤F(CR)≤C_1F(R)`, hence
(30.5) with `C_2=C_0C_1`.  Under the `R^{1+ε}` form,
`F(R_bc)≤(1+ε+o(1))F(R)`, and (30.5) follows with
`C_2=C_0(1+ε+o(1))`.  ∎

## 5. What is proved and what is not

- **Proved/formalized:** the zero-sum triple, the division by `d`, the
  radical divisibility, the Lean `n=5` reduction, and the universal
  reduction of note 29 on paper (nonzero small pair).
- **Theorem 2.2:** the only unproved Lean axiom.
- **(H1):** **open**.  A naive partition of
  `(1,1,2^m,-1,-(2^m+1))` gives huge ratios, but `H` is on a small pair
  there, so it is not a counterexample (note 36).
- **Comparison `F(CR)≤C_1(C)F(R)`:** proved in note 34 (no longer a
  hypothesis).
- **`z=0`:** for `n=5` the auxiliary estimate H1_0
  (`rad(H(H±1))≤CR`) is **open**; the large ratios in note 35 are
  artifacts of the wrong partition (that family has `H` on a nonzero
  small pair).  The case is open (note 32).  For `n≥6`, note 33 shows it
  descends to a subproblem of the open no-small-pair core.

The theorem is conditional; it does not prove `(H1)`.
