# 05. A conditional subexponential bound for the five-term abc conjecture

**Status:** draft / informal note. Not yet formalized in Lean.
**Depends on:** `04_four_term_weakened.md` (Lemma 1, case α = 1/2),
Pasten–Sepúlveda-Manso, arXiv:2406.05083.

---

## 1. Setup

Let x_1, ..., x_5 be pairwise coprime non-zero integers with x_1 + ... + x_5 = 0.
Put H := max_j |x_j| and R := rad(x_1 x_2 x_3 x_4 x_5). Assume H ≥ 2.

---

## 2. Main result

**Lemma 2 (conditional n=5 bound).**
There exist absolute constants κ > 0 (as in Theorem 2.2 of
Pasten–Sepúlveda-Manso) and, for each fixed τ > 0, a constant
C = C(τ, κ) > 0 such that the following holds.

Suppose there exists a partition {1,...,5} = I ⊔ J with |I| = 3, |J| = 2,
such that, writing z := Σ_{i∈I} x_i,

  (a) z ≠ 0;
  (b) H = max_{j∈J} |x_j|;
  (c) |z| ≤ H / exp( (log H)^τ · √(log_2^* H) ).

Then

  log H ≤ exp( C · (log_3^* R / log_2^* R) · log R ).       (★5)

**No uniformity in τ is claimed**: C(τ, κ) → ∞ as τ → 0.

---

## 3. Proof

**Step 1 — Coprimality of z with the complementary terms.**
After relabelling, I = {1,2,3} and J = {4,5}, so z = x_1 + x_2 + x_3 and
x_4 + x_5 = −z. We claim gcd(z, x_4) = gcd(z, x_5) = 1.

If p | z and p | x_4, then p | x_1+x_2+x_3+x_4 = −x_5, so p | x_5;
but gcd(x_4, x_5) = 1, so p = 1. Similarly for x_5. And gcd(x_4, x_5) = 1
by pairwise coprimality. Hence (|z|, |x_4|, |x_5|) is a triple of
**positive** pairwise coprime integers (all entries are nonzero by
hypothesis), and |z|, |x_4|, |x_5| satisfy a signed sum relation
that is analysed in Step 2.

**Step 2 — Sign analysis and identification of the abc triple.**
By (b), H = max(|x_4|, |x_5|); WLOG H = |x_4| ≥ |x_5|. By (c),
|z| < H (since exp((log H)^τ √(log_2^* H)) > 1 for H ≥ 2).

From z + x_4 + x_5 = 0 and |z| < |x_4| = H:
If x_4 and x_5 had the same sign, then |x_4 + x_5| = |x_4| + |x_5| ≥ H,
but |x_4 + x_5| = |z| < H, contradiction. So x_4 and x_5 have opposite
signs. If z and x_4 had the same sign, then x_5 = −(z + x_4) has
opposite sign to both, and |x_5| = |z| + |x_4| > |x_4| = H,
contradiction. Hence z and x_4 have opposite signs, so z and x_5 have
the same sign.

Consequently |x_4| = |x_5| + |z|, i.e. |x_5| + |z| = |x_4| = H.

Define the triple (a, b, c) := (|z|, |x_5|, |x_4|). Then:
- a, b, c > 0 and a + b = c = H;
- gcd(a, b) = gcd(z, x_5) = 1, gcd(a, c) = gcd(z, x_4) = 1,
  gcd(b, c) = gcd(x_5, x_4) = 1 (Step 1 and pairwise coprimality);
- R' := rad(bc) = rad(x_4 x_5). Since the x_j are pairwise coprime,
  R = rad(x_1 x_2 x_3) · rad(x_4 x_5) with coprime factors, so
  R' = rad(x_4 x_5) | R, and in particular R' ≤ R;
- R' ≥ 2 (since c = H ≥ 2);
- by (c), a = |z| ≤ H / exp((log H)^τ √(log_2^* H))
  = c / exp((log c)^τ √(log_2^* c)).

**Step 3 — Apply the abc bound from note 04 (case α = 1/2).
By Step 2, (a, b, c) is a triple of pairwise coprime positive integers
with a + b = c and a ≤ c/exp((log c)^τ √(log_2^* c)). We apply the
abc bound proved in Steps 2–4 of note 04 in the case α = 1/2 (this is
the abc consequence of Theorem 2.2 of Pasten–Sepúlveda-Manso, established
there as part of the proof of the abcd lemma). This gives

  log c ≤ exp( C' · (log_3^* R' / log_2^* R') · log R' ),

with C' = C'(τ, κ). Since R' ≤ R and F(u) = (log_3^* u / log_2^* u)·log u
is bounded on the compact initial range and eventually increasing (see
note 04, Step 5), we have F(R') ≤ C_1 · F(R) for an absolute C_1, so

  log c ≤ exp( C · (log_3^* R / log_2^* R) · log R )

with C := C' C_1. Since c = H, this is (★5).  ∎

---

## 4. Remarks

1. **What is new.** This gives a **conditional subexponential bound for
   n = 5**. To the best of our knowledge, after a literature check, no
   unconditional subexponential bound for `n = 5` seems to be recorded
   in the published literature. We do not claim priority; we only note
   that we are not aware of a predecessor.

2. **Why "H attained on J" is needed.** If H is attained on I (the
   triple side), then z is small but the elements of I individually may
   be large, and the reduction to a three-term abc is not immediate.
   This case is left open (see §5).

3. **z ≠ 0 is essential.** If z = 0, then (c) is vacuous, and the lemma
   would give an unconditional subexponential bound for abc on the
   triple (x_1, x_2, x_3), which is not known. The hypothesis z ≠ 0
   excludes this trivialization.

4. **Why rad(x_4 x_5), not rad(z x_4 x_5).** The claim
   rad(z x_4 x_5) ≤ R is false: e.g. (1, 5, 7, 11, −24), z = 13, and
   13 ∤ 1·5·7·11·24. But Lemma 1 of note 04 uses rad(bc) for the two
   non-small terms, which here are x_4, x_5, so R' = rad(x_4 x_5) | R
   is correct.

---

## 5. Open questions

1. **Case H attained on I.** If H = |x_i| for some i ∈ I, can one still
   reduce to a three-term abc? The natural attempt is to take
   y = x_4 + x_5 = −z, but gcd(y, x_i) need not be 1 for i ∈ I
   (e.g. x = (2, 3, 5, 7, −17), z = 10, gcd(z, x_1) = 2). A different
   argument seems needed.  The even more naive **repartitioning** attempt
   (move the maximum to the pair side) is ruled out for `τ = 1/2` and
   `H ≥ 11` (general `τ < 1`: `H ≥ H₀(τ)`) by
   `notes/17_H_on_I_obstruction.md`, which gives an explicit family where
   no pair containing the maximum has a small sum.

2. **Small pair in n = 5.** If y = x_1 + x_2 is small, then
   y + x_3 + x_4 + x_5 = 0 is a four-term equation, but y need not be
   coprime to x_3, x_4, x_5. Two approaches:
   - require two disjoint small pairs **plus an extra coprimality
     hypothesis**.  Disjointness alone does not make the sub-sums
     coprime: if `y = x_i + x_j` and `y' = x_k + x_l` are disjoint and
     `x_m` is the remaining term, then `y + y' = -x_m`, so
     `gcd(y, y') = gcd(y, x_m)`, which need not be `1`;
   - develop a version of the four-term lemma allowing non-coprime
     inputs.  Note that Theorem 1.2 of Pasten–Sepúlveda-Manso is stated
     for coprime `a, b, c`; replacing `rad(bc)` by `rad(abc)` does not by
     itself make it applicable to non-coprime triples.

3. **Generalisation to arbitrary n ≥ 5.** The natural pattern: partition
   {1,...,n} = I ⊔ J with |J| = 2 and H attained on J, require the
   sub-sum over I to be small, and reduce to a three-term abc. The
   coprimality argument (Step 1) generalises: gcd(Σ_{i∈I} x_i, x_j) = 1
   for j ∈ J, provided n − |I| = 2. This suggests a uniform treatment
   for all n ≥ 5, conditional on a suitable sub-sum hypothesis.

4. **Lean formalization.** Not started. Depends on note 04, which in
   turn depends on Theorem 2.2 of Pasten–Sepúlveda-Manso.

---

## 6. References

- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083.
- `04_four_term_weakened.md` (this repository).