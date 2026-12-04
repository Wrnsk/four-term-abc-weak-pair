# What would it take to prove H1_2?

H1_2 is the quadratic radical estimate

```
(H1_2)   R_bc^+ = rad(a(a+z)) ≤ C R²
```

for every `n≥5` tuple with a nonzero small pair and `H` off every small
pair.  This note records why it is not a combinatorial lemma and what a
proof would have to contain.

## 1. The extremal subfamily

Take

```
(1, 1, H, -2^a, -3^b),        H = 2^a + 3^b - 2.
```

The small pair is `(1,1)`, `z=2`, and `H` is off every small pair for
the tested range.  Then

```
R = 6·rad(H),        R_bc^+ = rad(H)·rad(2^a+3^b),
Q := R_bc^+/R² = rad(2^a+3^b) / (36·rad(H)).
```

So H1_2 implies the **uniform bound**

```
(Q)   rad(2^a+3^b) / rad(2^a+3^b-2) ≤ 36 C
```

for all `a,b` for which the tuple is valid.

## 2. Why the elementary routes fail

1. **Trivial size bound.**  `rad(a+z) ≤ |a+z| ≤ 2H` gives only
   `R_bc^+ ≤ 2H·rad(H)`, hence `R_bc^+ ≤ C R²` would follow from
   `H ≤ C' R`.  But `H/R` is unbounded in the smooth examples
   (`H=5·13^5`, `R=390`), so this is false.
2. **One-sided radical lower bounds.**  An `n`-term abc-type bound
   `R ≥ H^{1-ε}` gives `R² ≥ H^{2-2ε}`, which is not enough for
   `R_bc^+ ≤ C R²` when `rad(H(H+z))` is of size `H²`.
3. **Fixed-`S` S-unit finiteness.**  For a fixed finite set `S`,
   `2^a+3^b` and `2^a+3^b-2` being `S`-smooth has finitely many
   solutions (note 26), so `C(S)` exists.  But H1_2 needs a constant
   **uniform in `S` and in `H`**, which is exactly the hard part.
4. **Unconditional radical lower bounds are logarithmic, not
   polynomial.**  Stewart–Tijdeman gives
   `c < exp(K·rad(abc)^15)`, i.e. `rad(abc) ≥ (log c)^{1/15}`
   (see the [abc conjecture survey](https://en.wikipedia.org/wiki/Abc_conjecture)
   and [Waldschmidt's lecture notes](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/PuneIECM2026abc.pdf)).
   This does **not** give `R_bc ≤ C R^K` for a fixed `K`; the
   polynomial radical bound is exactly the abc-type statement, not a
   known theorem.  So replacing H1_2 by a weaker fixed-power `H1_K`
   does not bypass the wall.

## 3. What a proof would need

A proof of H1_2 would give, in particular, a uniform bound for the
radical ratio of two numbers of the form `N` and `N-2` where `N` is a
sum of two prime powers.  This is a uniform S-unit / radical problem of
the same class as the walls in notes 25/26; no elementary argument is
visible.

The certified record is `Q≥4335.13` at `(a,b)=(300,180)` (note 42).
The earlier `793` plateau was a sampling artifact; the data are now
consistent with slow growth and are not evidence for H1_2.

## 4. Conclusion

H1_2 should be kept as a **conditional hypothesis**.  Proving it is a
research-level problem, not a missing case split or a Lean gap.  The
same applies to H1_0_2 for the zero-pair family.

This note does not prove or refute H1_2; it identifies the obstruction.
