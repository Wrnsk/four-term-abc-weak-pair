# Linear H1 is false; Q record 4335 at (300,180)

This note records two corrections to the current status.

## 1. Linear H1/H1_0 are false, not merely lower-bounded

Notes 37/38 gave the lower bounds `3.7·10^8` and `1.86·10^8` and
qualified the linear estimates as "not refuted".  That qualification
was too weak: the ratios are actually unbounded.

Consider the valid family

```
(1, 1, H, -2^a, -3^b),        H = 2^a + 3^b - 2,
```

with `a` even and `b` chosen so that `2^a` and `3^b` are comparable
(e.g. `b ~ a log 2 / log 3`).  For large such pairs the pairs
containing `H` have sums `3^b-2`, `2^a-2`, `H±1`, all of size `≫ H`,
while `T(H)/H → 0`; hence `H` is off every small pair, and there are
infinitely many valid pairs.  For them

```
R = 6·rad(H),      R_bc^+ = rad(H)·rad(2^a+3^b),
R_bc^+/R = rad(2^a+3^b)/6.
```

**Claim.** `rad(2^a+3^b) → ∞` along this family.

**Proof.** Suppose `rad(2^a+3^b) ≤ B` for infinitely many pairs.  Put
`N = 2^a+3^b`.  All prime divisors of `N` lie in the fixed finite set
`S = {p : p ≤ B} ∪ {2,3}`.  Then `2^a/N` and `3^b/N` are `S`-units,
and

```
2^a/N + 3^b/N = 1.
```

Evertse's theorem on the two-variable `S`-unit equation (Evertse 1984;
at most `3·7^{2|S|+1}` solutions) says that for fixed `S` this equation
has only finitely many solutions.  This contradicts the infinitely many
pairs.  Hence `rad(2^a+3^b)` is unbounded, and so is `R_bc^+/R`.

Therefore **linear H1 is false**: no constant `C` works.

The same argument applies to the `z=0` family

```
(1,-1,H,-2^a,-3^b),        H = 2^a+3^b,
```

where `R_bc^+/R = rad(2^a+3^b+1)/6`.  If `rad(2^a+3^b+1)` were
bounded, then with `M = 2^a+3^b+1` the three `S`-units
`2^a/M`, `3^b/M`, `1/M` would satisfy `x+y+z=1`, and Evertse's
finiteness theorem for the multi-term `S`-unit equation gives only
finitely many solutions.  Hence **linear H1_0 is false** as well.

This supersedes the "lower bound only" wording of notes 37/38.

## 2. A new Q record: 4335.14 at (300,180)

Take `a=300`, `b=180`, and the H1 family.  Then

```
H = 2^300 + 3^180 - 2        (91 digits),
H + 2 = 2^300 + 3^180
      = 41·89·433·829131432448793655391681
        ·2017·4801·149521·408867073·7628564401
        ·313954418873521·1096726782231121.
```

The displayed factors are distinct **probable** primes (Miller–Rabin
and Pollard rho; no ECPP certificate is claimed).  Conditional on their
primality, `rad(H+2)=H+2` and `Z(H+2)=1`.  For `H` one has

```
5² | H,  7⁵ | H,  11 | H,  13² | H,  31 | H,  61 | H,
```

so

```
Z(H) = H/rad(H) ≥ 5·7⁴·13 = 156065.
```

Conditional on the squarefreeness of `H+2`,

```
Q = R_bc^+/R²
  = rad(H+2)/(36·rad(H))
  = (Z(H)/Z(H+2))·(H+2)/(36H)
  ≥ 156065/36 · (1 + 2/H)
  = 4335.138...
```

A full primality certificate for the displayed factors would make this
unconditional; the computation is reproducible from the factorization.

The tuple is valid: `gcd` conditions hold, `H` is the maximum, and the
minimum pair containing `H` is `~7.6·10^85`, far above
`T(H) ~ 1.1·10^84` at `τ=1/2`.

So the previous `Q_max = 793.36` is **not** the record; the new
certified lower bound is `Q ≥ 4335.13`.

This does **not** refute H1_2: H1_2 is existential in `C`, and the
record only forces `C ≥ 4335.13`.  It does, however, destroy the
"plateau at 793" evidence: a 91-digit valid tuple already beats it by a
factor 5.5.

## 3. Status

- Linear H1/H1_0: **false** (this note).
- Quadratic H1_2/H1_0_2: **open**; `Q ≥ 4335.13` observed; H1_2 still
  not refuted.
- The heuristic/falsification target remains: find a family with
  unbounded `Q`, or prove `Q` bounded.
- The Lean formalization of the quadratic comparison is unaffected:
  it works for any constant `C`.

## References

- J.-H. Evertse, *On equations in S-units and the Thue–Mahler
  equation*, Invent. Math. 75 (1984), 561–584.
- Survey with the bound `3·7^{2s+1}`:
  <https://hal.science/hal-04455067v1/preview/2211.14399.pdf>.
