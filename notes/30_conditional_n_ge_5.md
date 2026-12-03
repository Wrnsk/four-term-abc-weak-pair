# The conditional `n ≥ 5` theorem (nonzero small pair)

Notes 19–29 reduce the `n ≥ 5` case to a single radical estimate,
**provided the small pair has a nonzero sum**.  This note states the
resulting conditional theorem.

The examples of notes 35/36 are partition artifacts, but H1 itself is
**false**: the valid family

```
(1, 1, H, -2^a, -3^b),      H = 2^a+3^b-2,
```

with `H` off every small pair, gives `R_bc^+/R = rad(2^a+3^b)/6`,
reaching `3.7·10^8` at `a=30,b=19` and growing (note 37).  So the
nonzero-small-pair radical route is dead.

H1_0 (`n=5,z=0`) is also **false** (note 38): the valid family
`(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`, has only the zero pair, `H` off all
pairs, and gives `R_bc^+/R = rad(2^a+3^b+1)/6`, reaching
`1.86·10^8` at `a=30,b=19`.  So the entire radical route for `n≥5` is
dead; only the no-small-pair / full abc-type input remains.

The `z=0` case is not covered: for `n=5` H1_0 is **false** (note 38),
so the case is open (note 32); for `n≥6` it descends to a subproblem
of the open no-small-pair core (note 33).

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

**H1 is false** (note 37): the valid family
`(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, has `H` off every small pair and
gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching `3.7·10^8` at
`a=30,b=19` and growing.  The theorem cannot be applied.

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
- **(H1):** **false** (note 37).  The valid family
  `(1,1,H,-2^a,-3^b)`, `H=2^a+3^b-2`, has `H` off every small pair and
  gives `R_bc^+/R = rad(2^a+3^b)/6`, reaching `3.7·10^8` at
  `a=30,b=19`.
- **Comparison `F(CR)≤C_1(C)F(R)`:** proved in note 34 (no longer a
  hypothesis).
- **`z=0`:** for `n=5` the auxiliary estimate H1_0
  (`rad(H(H±1))≤CR`) is **false** (note 38): the valid family
  `(1,-1,H,-2^a,-3^b)`, `H=2^a+3^b`, gives
  `rad(2^a+3^b+1)/6`, reaching `1.86·10^8`.  The case is open
  (note 32).  For `n≥6`, note 33 shows it descends to a subproblem of
  the open no-small-pair core.

The theorem is conditional; its hypothesis `(H1)` is false (note 37),
so it cannot be applied.  H1_0 is also false (note 38); the entire
radical route is dead.
