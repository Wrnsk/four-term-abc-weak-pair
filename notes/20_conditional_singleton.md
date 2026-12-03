# A conditional small-singleton lemma

Note 19 showed that the small-singleton reduction changes the radical
from `R` to `R_bc = rad(x_1·(x_1-z))`, and that `x_1-z` can contain
new primes.  The quantity `R'' ≤ rad(z)·R_bc` is an upper bound.  This
note states what the reduction gives **under an extra radical
hypothesis**, so that the dependency is explicit.

It is a conditional result: it does not close the `H`-on-`I` case, it
identifies the missing estimate.

> **Correction (the theorem's radical).**  Theorem 2.2 uses `rad(bc)`,
> not `rad(abc)`.  Define
> `R_bc := rad(x_1·(x_1-z))`; the `R'' = rad(z·x_1·(x_1-z))` used below
> is `≤ rad(z)·R_bc`, only an upper bound.  The lemma remains true with
> `R''`, but its hypothesis can be weakened to `R_bc ≤ C R`.  In the
> prime family `z=2`, all family-A ratios below should be halved; see
> note 19.

## 1. Setup

Let `x_1, ..., x_5` be pairwise coprime nonzero integers with

```
x_1 + ... + x_5 = 0,        H = max_i |x_i|,
```

and suppose `H` is attained on `I = {1,2,3}`.  Relabel within `I`, and
replace all `x_i` by `-x_i` if necessary, so that

```
x_1 = H > 0.
```

Then

```
z := x_1 + x_2 + x_3 = -(x_4 + x_5),        |z| small.
```

Assume `z ≠ 0` and `x_2 + x_3 ≠ 0` (equivalently `z ≠ x_1`); then `w ≠ 0`,
so all three terms of the divided triple are nonzero.  Put

```
d := gcd(z, x_1),        z_1 := z/d,   y_1 := x_1/d,
w := (x_2 + x_3)/d = (z - x_1)/d.
```

Then

```
-z_1 + y_1 + w = 0,                                       (20.1)
```

and the three terms are pairwise coprime: `gcd(z_1,y_1)=1`,
`gcd(z_1,w)=gcd(z_1,z_1-y_1)=1`, and `gcd(y_1,w)=1`.  This division
step is what allows the `R < H` examples of note 17, where
`gcd(z,x_1) = 4, 2, 2`, to be covered.

Let `a' ≤ b' ≤ c'` be the absolute values of the three terms of
(20.1), ordered increasingly.  Since the three terms sum to zero, the
largest absolute value is the sum of the other two:

```
a' + b' = c'.                                             (20.2)
```

Also, since one of the terms is `y_1 = H/d`,

```
c' ≥ H/d,      and      a' ≤ |z_1| = |z|/d.                (20.3)
```

Define

```
R     = rad(x_1 x_2 x_3 x_4 x_5),
R_bc  = rad(x_1 · (x_1 - z)),
R_abc = rad(z · x_1 · (x_1 - z)) ≤ rad(z) · R_bc.
```

Theorem 2.2 uses `rad(bc)`, so the relevant radical is the `bc`-part
of the divided triple:

```
R'''_bc = rad(y_1 · w) = rad( (x_1/d) · ((x_1-z)/d) ),
```

which divides `R_bc`, hence `R'''_bc ≤ R_bc`.  The quantity
`R''' = rad(z_1 · y_1 · w) = rad(z_1) · R'''_bc` is the old `abc`
radical, an upper bound; it is not the theorem's radical.

## 2. The conditional lemma

**Lemma.**  Work in the setup of §1 (in particular `z ≠ 0` and
`d = gcd(z,x_1)`).  Assume:

1. `|z| ≤ H^{1-η}` for some fixed `0 < η < 1`;
2. `R_bc ≤ C R` for some constant `C` (the stronger `R'' ≤ C R` is
   also sufficient);
3. `x_2 + x_3 ≠ 0` (so `a' > 0`) and `2 ≤ R`.

Then there is a constant `C_1` (depending on `η`, `C`, and the constants
of Theorem 2.2) such that

```
log H  ≤  exp( C_1 F(R) ).                                (20.4)
```

If instead `R_bc ≤ R^{1+o(1)}` (or the stronger
`R'' ≤ R^{1+o(1)}`), then (20.4) holds with a larger constant
(for large `R`).  Indeed, `R_bc ≤ R^{1+o(1)}` gives
`F(R_bc) ≤ (1+o(1)) F(R)` (the iterated logarithms change by `o(1)`),
and substituting into (20.7)–(20.9) gives the claim.

## 3. Proof

**Step 1: reduce to a coprime triple.**  By §1, (20.1) is a three-term
equation in pairwise coprime integers.  Let `a',b',c'` be as above.

We claim `a' ≤ (c')^{1-η}`.  Indeed, `a' ≤ |z_1| = |z|/d`
(the smallest absolute value is at most `|z_1|`), while `c' ≥ H/d`, so

```
(c')^{1-η} ≥ (H/d)^{1-η} = H^{1-η}/d^{1-η} ≥ H^{1-η}/d ≥ |z|/d ≥ a',
```

where we used `d ≥ 1` and `|z| ≤ H^{1-η}`.

If `H < 2^{1/η}`, then `c' ≤ H ≤ 2^{1/η}` is bounded, and (20.4) is
trivial after enlarging `C_1`.  For `H ≥ 2^{1/η}` we have
`|z| ≤ H^{1-η} ≤ H/2`, hence `a' = |z_1|` is the smallest term and the
two largest terms are `y_1` and `w` (in some order).  Thus the
theorem's radical `rad(b'c')` is exactly `R'''_bc = rad(y_1 w)`.

**Step 2: apply Theorem 2.2.**  The theorem gives

```
log(c'/a') / log_2^* c'  ≤  exp( κ F(R'''_bc) )          (20.5)
```

for the constant `κ` of Theorem 2.2 (this is the form with the
`log_2^* c'` denominator; see note 04, eq. (2.1)).  The theorem's
radical is exactly `rad(b'c') = R'''_bc`, and
`R'''_bc ≤ R_bc`.  Since `a' ≤ (c')^{1-η}`,

```
η log c' / log_2^* c'  ≤  exp( κ F(R'''_bc) ).             (20.6)
```

**Step 3: absorb `log_2^*`.**  From (20.6), the elementary absorption of
note 04, Steps 3–4 gives, for every `ε > 0`,

```
log c'  ≤  exp( (κ+ε) F(R'''_bc) + O(1) )                 (20.7)
```

after enlarging the constant (the `log_2^*` factor is absorbed into the
exponential; the underlying `log_3^* = o(log log)` absorption is the
same as in `step3_div` / `step4_log`, although those Lean lemmas are
used in the `(W)` route, not in this `η`-route).  For bounded `c'` this is trivial after enlarging the
constant; note 04, Step 5(v) treats the compact range, and we absorb
that absolute constant into `C_1` below.  We do not claim the sharp
constant `κ+1`.

**Step 4: replace `R'''_bc` by `R`.**  Since
`R'''_bc ≤ R_bc ≤ C R`, we need a
comparison for `F(C R)` with `C > 1`.  There is a constant `C_1(C)`
such that

```
F(C R)  ≤  C_1(C) · F(R)        (R ≥ 2).                  (20.8)
```

This is the compactness/comparison step of note 04, Step 5; it is
proved in note 34.  For large `R` the ratio `F(CR)/F(R)` tends to `1`,
and on the compact range it is bounded.  Note that note 04 states only
`F(R') ≤ C1 F(R)` for `R' ≤ R`; the case `CR > R` is the same argument
but is not literally one of its displayed lemmas, so we cite it as a
compactness step rather
than as `F(CR)=F(R)+O_C(1)`.

Substituting into (20.7),

```
log c'  ≤  exp( (κ+ε) C_1(C) F(R) + O(1) )
        ≤  exp( C_1 F(R) )                                (20.9)
```

for a suitable `C_1` (enlarge the constant to absorb `ε`, `C_1(C)` and
the compact-range constant; `F(R) ≥ c_0 > 0` by note 04, Step 5(iii)).

**Step 5: return from `c'` to `H`.**  By (20.3),
`log(H/d) ≤ log c' ≤ exp(C_1 F(R))`.  Also `d ≤ |z| ≤ H^{1-η}`, so
`log d ≤ (1-η) log H`.  Hence

```
log H  =  log(H/d) + log d
       ≤  exp(C_1 F(R)) + (1-η) log H,
```

so `η log H ≤ exp(C_1 F(R))` and

```
log H  ≤  (1/η) exp(C_1 F(R))  =  exp( C_1 F(R) - log η )
       ≤  exp( (C_1 + (-log η)/c_0) F(R) )
```

for `0 < η < 1`, using again `F(R) ≥ c_0 > 0`.  This proves (20.4)
with `C_1` enlarged by `(-log η)/c_0`.

## 4. What is missing

The radical estimate (condition 2 in the lemma) is the full form of the
estimate that note 19 could not prove.  The theorem's radical is
`R_bc = rad(x_1·(x_1-z))`, which already contains the auxiliary factor
`rad(x_1-z)`.  The quantity `R'' = rad(z)·R_bc` contains `rad(z)` in
addition, so `R'' ≤ C R` is **stronger** than the needed
`R_bc ≤ C R`; the small factor `rad(z)` is not the obstruction, and the
family-A ratios computed with `R''` are too large by `rad(z)` (by `2`
in the prime family).

The correct numerical maxima are `R_bc/R = 3.438` (family A,
`H=13721`), `8.678` and `29.145` for larger smooth sets; family B gives
`153.374` (note 19).  Large ratios require consecutive numbers such as
`(H-1)/2`, `(H-3)/2` to be smooth, an `S`-unit-type rarity; a
**uniform** bound `R_bc ≤ C R` is a stronger radical-ratio statement,
not a consequence of fixed-`S` finiteness.  It remains open.

## 5. Scope

- This is **not** a proof of the `H`-on-`I` case.  It is a conditional
  reduction: in the setup of §1, with `|z| ≤ H^{1-η}`, the case would
  follow from a uniform radical estimate `R_bc ≤ C R` (or
  `R_bc ≤ R^{1+o(1)}`) for the relevant tuples.  The lemma as written
  uses the stronger `R'' ≤ rad(z)·R_bc`; it holds a fortiori.
- The division by `d = gcd(z,x_1)` means the lemma covers the `R < H`
  examples of note 17 (where `d = 4,2,2`), not only the prime family.
- For the `|J| ≥ 3` family of note 18, the roles of `z` and the
  complementary sum are interchanged: there `z = -1` and
  `x_2+x_3 = -(x_1+z)`, so the theorem radical is
  `R_bc = rad(x_1·(x_1+z))` (for `z=-1`, `rad(H(H-1))`).  The same
  conditional argument applies with this replacement, and the missing
  input is again the radical estimate.  For general `z` in `|J|=3`,
  note 24 has the analogue `R_bc = rad(a·(z+a))`, excluding the small
  term `z`.
- The constant hypothesis `R_bc ≤ C R` is **numerically challenged**:
  the targeted searches of note 19 give `R_bc/R = 3.438`, `8.678`,
  `29.145` for family A and `153.374` for family B, so no small uniform
  constant is supported.  The weaker `R_bc ≤ R^{1+o(1)}` (also in the
  lemma) is **not** refuted; for the `29.145` example the exponent is
  `≈ 1.055`, compatible with `o(1)`.  The conditional lemma remains
  conditional; only its constant-`C` form is in doubt.
- The Lean formalization (`ConditionalSingleton.lean`) proves a
  **related** transfer: it assumes `(W)` and `rad(a*b*c) ≤ R` and uses
  `step4_log`; it does **not** formalize the power-saving route
  `a' ≤ (c')^{1-η} → (20.4)` of this note, nor the `F(CR)` comparison
  (proved on paper in note 34).  It is not literally the lemma above.
- The `n = 5` reduction (the division by `d`, the triple, and the
  radical divisibility) **is** formalized in `N5Triple.lean`.  What is
  missing: the `(W)` transfer, the Lean formalization of the `C_0`
  comparison (paper proof in note 34), and the link `H ≤ c*d`,
  `d ≤ H^{1-η}` from the max data.  All three are explicit hypotheses
  in the Lean interfaces.
