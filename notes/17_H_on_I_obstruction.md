# The `H`-on-`I` case: a no-go for repartitioning

Note 05 proves a conditional `n = 5` bound when `H` is attained on the
complementary pair `J` (the "pair side").  The remaining case is `H`
attained on the triple side `I`.  A natural attempt is to **repartition**:
choose another pair `J'` containing the maximal element, so that `H` is
attained on `J'`, and hope that the complementary triple sum is still
small.

This note gives an explicit family showing that this repartitioning
**fails** for `τ = 1/2` (the case of notes 04/05/06), and more generally
for `τ < 1` once `H` is large enough.  It is a no-go for the simple
reduction, not a counterexample to the conjecture.

## 1. The family

Let `H ≥ 11` be a prime with `H ≡ 5 (mod 6)` (the case `H = 5` is a
small exception: `z = 2 > T(5)`; there are infinitely many such primes
by Dirichlet's theorem), and put

```
x_1 = H,
x_2 = -(H-1)/2,
x_3 = -(H-3)/2,
x_4 = -3,
x_5 = 1.
```

Then:

1. `x_1 + ... + x_5 = 0`;
2. `max_i |x_i| = H = |x_1|`;
3. the `x_i` are pairwise coprime;
4. `z := x_1 + x_2 + x_3 = 2`;
5. `x_4 + x_5 = -2`;
6. every pair containing `x_1` has sum at least `(H+1)/2` in absolute
   value.

Indeed, (1) is immediate:
`H - (H-1)/2 - (H-3)/2 - 3 + 1 = H - (H-2) - 2 = 0`.
For (2), `(H-1)/2 < H` and `(H-3)/2 < H`.
For (3), `H` is prime and larger than every other absolute value; the
two halves differ by `1`, and `H ≡ 5 (mod 6)` gives
`(H-1)/2 ≡ 2` and `(H-3)/2 ≡ 1 (mod 3)`, so none of them is divisible
by `3`; `x_4 = -3` is coprime to all of them, and `x_5 = 1` is coprime
to everything.
For (6), the sums with `x_1` are

```
(H+1)/2,  (H+3)/2,  H-3,  H+1,
```

whose minimum absolute value is `(H+1)/2` for `H > 7` (indeed
`(H+1)/2 < H-3` exactly when `H > 7`).

## 2. The threshold for `τ < 1`

Let

```
T(H) = H / exp( (log H)^τ · sqrt(log_2^* H) ).
```

For `τ = 1/2` and `H ≥ 11`,

```
(log H)^{1/2} · sqrt(log_2^* H) ≥ (log 11)^{1/2} > 1.5,
```

so `T(H) < H/2`.  Also `T(H) > 2` for `H ≥ 11` (one checks directly
that the minimum over `H ≥ 11` is at `H = 11`).  Hence

```
2 ≤ T(H)  <  H/2  <  (H+1)/2.
```

For general `τ < 1`, the same conclusion holds for `H ≥ H_0(τ)`:
`(log H)^τ sqrt(log_2^* H) → ∞` and is `o(log H)`, so `T(H) → ∞` and
`T(H)/H → 0`.  The threshold `H_0(τ)` depends on `τ` (for `τ = 0.9`,
for instance, `T(11) < 2`).

## 3. The obstruction

Take the family of §1.  For the partition `I = {1,2,3}`, `J = {4,5}`:

- `H` is attained on `I`, not on `J`;
- `z = 2 ≤ T(H)` (for `τ = 1/2` and `H ≥ 11`; for general `τ < 1`,
  `H ≥ H₀(τ)`), so the small-triple-sum hypothesis (c) of note 05 holds;
- `x_4 + x_5 = -2`, so the complementary pair is small.

Now try to repartition so that `H` is attained on the pair side.  Any
pair `J'` with `H = max_{j∈J'} |x_j|` must contain `x_1`.  Write
`J' = {1,k}`.  The complementary triple sum is

```
z' = -(x_1 + x_k),
```

so the smallness condition (c) for this partition is
`|x_1 + x_k| ≤ T(H)`.  But by (6), `|x_1 + x_k| ≥ (H+1)/2 > T(H)`.
Hence **no** partition with `H` on the pair side satisfies (c).

This is the no-go: the `H`-on-`I` case cannot be reduced to the
`H`-on-`J` case of note 05 by repartitioning.

### 3.1 The `R < H` regime

The numerical examples in this subsection use `τ = 1/2`; the
thresholds are τ-dependent.  The non-smooth example in §3.2 is
explicitly at `τ = 3/4` and is not part of the `τ = 1/2` list.

In the prime family of §1, `H` is prime, so `R = rad(x_1 ... x_5) ≥ H`.
The **Corollary 2 form** `log H ≪_ε R^ε` is then trivial for large `H`
(since `R ≥ H`, the right-hand side grows like `H^ε`, much faster than
`log H`).  The stronger form of note 05/Lean,
`log H ≤ exp(C F(R))`, is not addressed by this remark; it is also true
for `R ≥ H` and large `H`, but requires a separate estimate.  So the
prime family only rules out the reduction in a regime where the
Corollary 2 estimate is easy.

The obstruction is not confined to that regime.  A small search
(`computations/search_R_lt_H_obstruction.py`) finds, already for
`H = 32`:

```
(32, -27, -1, -5, 1),    z = 4,   R = rad(2^5 · 3^3 · 5) = 30 < 32,
T(32) ≈ 4.016,   pairs with H: 5, 31, 27, 33.
```

Here `R < H`, so the desired bound is nontrivial; `z = 4 ≤ T(32)`, but
the smallest pair containing `H` has sum `5 > T(32)`.  Thus the
repartitioning fails in the hard regime too.

A restricted smooth search (`computations/search_power_of_two_H_on_I.py`)
finds further examples for `H = 2^k`:

```
H = 256:  (256, -243, -11, -1, -1),  z = 2,  R = 66,
          T(256) ≈ 11.743,  pairs with H: 13, 245, 255, 255;

H = 1024: (1024, -289, -729, -5, -1),  z = 6,  R = 510,
          T(1024) ≈ 26.263,  pairs with H: 735, 295, 1019, 1023.
```

In both cases `R < H`, `z ≤ T(H)`, and the smallest pair containing `H`
is `13 > T(256)` and `295 > T(1024)`.  So the `R < H` obstruction is
**not** a small-`H` artifact; it persists at least to `H = 1024`.

Whether it persists for arbitrarily large `H` is open.  The search is
restricted to `A, B, A-z` that are smooth in the primes `3, 5, 7, 11,
13, 17` and to small `C`; it covers `H = 2^k` up to `2^30` and finds no
further examples beyond `H = 1024`.  This may be a finite list, or a
sporadic sequence; the present data do not decide it.

### 3.2 The search is restricted

The search for the `R < H` examples is restricted to `A, B, A-z` that
are smooth in `{3,5,7,11,13,17}`, and to small `C`.  **`R < H` alone does
not force smoothness.**  For example,

```
(H, -B, -(A-z), C, -(z+C)) = (32768, -32761, -5, -1, -1)
```

has `H = 2^15`, `B = 181^2`, `z = 2`, and
`R = rad(2^15 · 181^2 · 5) = 2 · 181 · 5 = 1810 < 32768 = H`, but `B`
has a prime factor `181` far outside the smooth set.

At `τ = 1/2` this tuple is **not** an obstruction: its smallest pair
with `H` is `7`, below `T(32768) ≈ 235.8`.  But at `τ = 3/4`,
`T(32768) ≈ 4.65`, so `z = 2 ≤ T < 7 = min pair`, while `R = 1810 < H`.
Thus it **is** a non-smooth `R < H` obstruction at `τ = 3/4`.  So
non-smooth obstructions do exist (for some `τ`), and the restricted
smooth search is not exhaustive for all `τ`.  This is a side question
about the obstruction search, not an input to the main conditional
bound; the statement in `lean/README.md` and `notes/13` that
`theorem_2_2` is the only unproved input refers to the main development.

## 4. What this does and does not show

- It does **not** contradict the five-term abc conjecture or the
  conditional bound.  The tuple is perfectly legitimate; it simply
  falls outside the hypothesis of note 05 for every partition.
- It does show that the **simple reduction** ("move the maximum to the
  pair side") is not available.  A genuinely different argument is
  needed for the `H`-on-`I` case.

## 5. Possible directions

1. **Non-coprime four-term lemma.**  Apply a version of the four-term
   bound to a quadruple such as `(H, -(H-1)/2, -(H-3)/2, -2)` allowing
   non-coprime inputs.  In the family, `z = 2` and exactly one of
   `x_2, x_3` is even (the halves differ by `1`), so `gcd(z, x_i) = 2`
   for exactly one `i ∈ {2,3}`; non-coprimality is **unavoidable**, not
   occasional.  The quadruple also fails the small-pair hypothesis of
   note 04 (all pair sums are `≥ (H+1)/2`), so this route needs both a
   non-coprime version **and** a different smallness mechanism.  Note
   that Theorem 1.2 of Pasten–Sepúlveda-Manso is stated for coprime
   `a, b, c`; replacing `rad(bc)` by `rad(abc)` does not by itself make
   it applicable to non-coprime triples.
2. **Two disjoint small pairs.**  They do **not** automatically have
   coprime sub-sums: if `y = x_i + x_j` and `y' = x_k + x_l` are disjoint
   and `x_m` is the remaining term, then `y + y' = -x_m`, so
   `gcd(y, y') = gcd(y, x_m)`, which need not be `1`.  An additional
   coprimality hypothesis is needed.  At `τ = 1/2` the family has only
   one small pair (`x_4 + x_5`); for smaller `τ` other pairs may also be
   small, but they share a term and are not disjoint.  So this does not
   help here.
3. **A direct argument for `H` on `I`.**  Use the fact that the three
   elements of `I` sum to a small `z` to build a different three-term
   equation, or a four-term equation with controlled gcds.
4. **Computational search for further obstructions.**  The family of
   §1 is a one-parameter family; it would be useful to know whether
   every `H`-on-`I` tuple has a similar "rigid" structure, or whether
   repartitioning works outside this family.

## 6. Conclusion

The `H`-on-`I` case is a barrier for the note-05 **repartitioning**
argument.  The family above is a clean, explicit witness that the natural
"move the maximum to the pair side" reduction cannot work for `τ = 1/2`
and `H ≥ 11` (general `τ < 1`: `H ≥ H₀(τ)`).  It does not rule out other
reductions (e.g. a non-coprime four-term bound); it only shows that this
one is unavailable.
