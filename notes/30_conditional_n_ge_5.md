# The conditional `n ≥ 5` theorem (nonzero small pair)

Notes 19–29 reduce the `n ≥ 5` case to a single radical estimate,
**provided the small pair has a nonzero sum**.  This note states the
resulting conditional theorem.

The **linear** radical estimates H1 (nonzero small pair) and H1_0
(`n=5,z=0`) are **not refuted**: notes 37/38 give valid families whose
ratios reach `3.7·10^8`/`1.86·10^8`, but a finite ratio does not prove
unboundedness.  The theorem only needs an `F`-comparison, and the
**quadratic** estimates

```
(H1_2)    R_bc^+ ≤ C R^2,
(H1_0_2)  rad(H(H±1)) ≤ C R^2
```

are sufficient (note 39) and are **not refuted**: the exponent
`K=log(R_bc)/log(R)` can exceed `2` (e.g. `3.12` for
`(1,1,H,-2^18,-3^13)`), but `Q=R_bc/R²` reaches only `≈793` in the
search.  A finite `Q` does not refute an existential constant, so the
quadratic route survives.

The `z=0` case is not covered by the linear reduction: for `n=5` it
reduces to H1_0_2 (or is open, note 32); for `n≥6` it descends to a
subproblem of the open no-small-pair core (note 33).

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

**(H1_2) Quadratic radical estimate.**  There is a constant `C` such
that for every tuple as above (with a chosen nonzero small pair),

```
R_bc^+ = rad(a(a+z)) ≤ C R^2,      R = rad(x_1 · ... · x_n).  (30.3)
```

In the orientation where `H` is on the small pair,
`R_bc = rad(aw) | R`, so the linear bound holds with `C=1`; `H1_2` is
only needed when `H` is off the small pair.

The **linear** estimate `R_bc^+≤C R` is not refuted (note 37): the
valid family `(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, has `H` off every
small pair and gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching `3.7·10^8`
(a lower bound on `C`).  The quadratic `H1_2` is not refuted by this
family: `Q=R_bc/R²`
reaches `≈793`, and a finite `Q` does not refute an existential
constant (note 39).  The exponent `K` can exceed `2`, but that alone is
not a refutation.

**Comparison (proved).**  Note 34 proves `F(C R)≤C_1(C)F(R)`; note 39
proves the quadratic version

```
F(C R^2) ≤ C_2(C) F(R)        (R ≥ 2).                        (30.4)
```

Both are unconditional.

## 4. Conditional theorem

**Theorem (conditional on Theorem 2.2 and (H1_2)).**  Under the
hypotheses of §1 (in particular a **nonzero** small pair sum) and
`H1_2`, there is a constant `C_final` such that

```
log H ≤ exp( C_final F(R) ).                                  (30.5)
```

**Proof.**  By (30.2), `log H ≤ exp(C_0 F(R_bc))`.  Under (30.3),
`R_bc≤R_bc^+≤C R^2`; `F` is nondecreasing (note 34, §1.1), and the
quadratic comparison of note 39 gives
`F(R_bc)≤F(C R^2)≤C_2(C)F(R)`, hence (30.5) with
`C_final=C_0·C_2(C)`.  ∎

## 5. What is proved and what is not

- **Proved/formalized:** the zero-sum triple, the division by `d`, the
  radical divisibility, the Lean `n=5` reduction, and the universal
  reduction of note 29 on paper (nonzero small pair).
- **Theorem 2.2:** the only unproved Lean axiom.
- **Linear H1:** **not refuted** (note 37).  The valid family
  `(1,1,H,-2^a,-3^b)` gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching
  `3.7·10^8` at `a=30,b=19`; this is a lower bound on `C`.
- **Quadratic H1_2:** **open** and sufficient (note 39); `Q=R_bc/R²`
  reaches only `≈793`, so the family does not refute H1_2 (`K` can
  exceed `2`, but a finite `Q` does not refute an existential constant).
- **Comparisons:** `F(CR)≤C_1(C)F(R)` (note 34) and
  `F(CR^2)≤C_2(C)F(R)` (note 39) are proved.
- **`z=0`:** for `n=5` the linear H1_0
  (`rad(H(H±1))≤CR`) is **not refuted** (note 38): the valid family
  `(1,-1,H,-2^a,-3^b)` gives `rad(2^a+3^b+1)/6`, reaching
  `1.86·10^8` (a lower bound).  The quadratic H1_0_2 (`≤C R^2`) is
  **open** and sufficient.  For `n≥6`, note 33 shows `z=0` descends to a subproblem
  of the open no-small-pair core.

The theorem is conditional on the quadratic `H1_2`; the linear H1/H1_0
are not refuted (they only have large lower bounds), and the quadratic
versions are open.  The radical route survives in quadratic form.
