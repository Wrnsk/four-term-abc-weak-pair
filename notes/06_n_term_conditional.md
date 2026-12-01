# 06. A conditional subexponential bound for the n-term abc conjecture (n ≥ 5)

**Status:** draft / informal note. Not yet formalized in Lean.
**Depends on:** `04_four_term_weakened.md` (abc bound, case α = 1/2),
Pasten–Sepúlveda-Manso, arXiv:2406.05083.

---

## 1. Setup

Fix `n ≥ 5`. Let `x_1, ..., x_n` be pairwise coprime non-zero integers with
`x_1 + ... + x_n = 0`. Put

    H := max_j |x_j|,       R := rad(x_1 x_2 ... x_n).

Assume `H ≥ 2` (the case `H = 1` is trivial; in that case all `|x_j| = 1`,
and the conclusion holds trivially).

---

## 2. Main result

**Lemma 3 (conditional n-term bound, n ≥ 5).**
There exist absolute constants `κ > 0` (as in Theorem 2.2 of
Pasten–Sepúlveda-Manso) and, for each fixed `τ > 0`, a constant
`C = C(τ, κ) > 0` such that the following holds.

Suppose there exists a partition `{1, ..., n} = I ⊔ J` with `|J| = 2`,
say `J = {j_1, j_2}`, such that, writing `z := Σ_{i∈I} x_i = −(x_{j_1} + x_{j_2})`,

  (a) `z ≠ 0`;
  (b) `H = max(|x_{j_1}|, |x_{j_2}|)`;
  (c) `|z| ≤ H / exp( (log H)^τ · √(log_2^* H) )`.

Then

    log H ≤ exp( C · (log_3^* R / log_2^* R) · log R ).       (★n)

**No uniformity in `τ` is claimed**: `C(τ, κ) → ∞` as `τ → 0`.

---

## 3. Proof

**Step 1 — Coprimality of `z` with the two complementary terms.**
Suppose a prime `p` divides `z` and `x_{j_1}`. Then
`p | z + x_{j_1} + x_{j_2} = 0`, so `p | x_{j_2}`; but
`gcd(x_{j_1}, x_{j_2}) = 1` by pairwise coprimality, hence `p = 1`.
So `gcd(z, x_{j_1}) = 1`. The same argument gives `gcd(z, x_{j_2}) = 1`,
and `gcd(x_{j_1}, x_{j_2}) = 1` by hypothesis.

Therefore `(|z|, |x_{j_1}|, |x_{j_2}|)` is a triple of **positive**
pairwise coprime integers (all entries are non-zero by hypothesis and by
`z ≠ 0`).

**Step 2 — Sign analysis and identification of the abc triple.**
By (b), `H = max(|x_{j_1}|, |x_{j_2}|)`; WLOG `H = |x_{j_1}| ≥ |x_{j_2}|`.
By (c), `|z| < H` (since `H ≥ 2` implies `exp((log H)^τ √(log_2^* H)) > 1`).

From `z + x_{j_1} + x_{j_2} = 0`:
- If `x_{j_1}` and `x_{j_2}` had the same sign, then
  `|x_{j_1} + x_{j_2}| = |x_{j_1}| + |x_{j_2}| ≥ H`, but
  `|x_{j_1} + x_{j_2}| = |z| < H`, contradiction.
- If `z` and `x_{j_1}` had the same sign, then `x_{j_2} = −(z + x_{j_1})`
  would have opposite sign to both, with `|x_{j_2}| = |z| + |x_{j_1}| > H`,
  contradiction.

Hence `z` and `x_{j_1}` have opposite signs, and `z` and `x_{j_2}` have the
same sign. Consequently `|x_{j_1}| = |z| + |x_{j_2}|`.

Define the triple `(a, b, c) := (|z|, |x_{j_2}|, |x_{j_1}|)`. Then:
- `a, b, c > 0` and `a + b = c = H`;
- `gcd(a, b) = gcd(z, x_{j_2}) = 1`, `gcd(a, c) = gcd(z, x_{j_1}) = 1`,
  `gcd(b, c) = gcd(x_{j_2}, x_{j_1}) = 1` (Step 1);
- `R' := rad(bc) = rad(x_{j_1} x_{j_2})`. Since the `x_j` are pairwise
  coprime, `R = rad(x_{j_1} x_{j_2}) · rad(∏_{i ∉ J} x_i)` with coprime
  factors; hence `R' | R`, in particular `R' ≤ R`;
- `R' ≥ 2` (since `c = H ≥ 2`);
- by (c), `a = |z| ≤ H / exp((log H)^τ √(log_2^* H))
  = c / exp((log c)^τ √(log_2^* c))`.

**Step 3 — Apply the abc bound from note 04 (case `α = 1/2`).**
By Step 2, `(a, b, c)` is a triple of pairwise coprime positive integers
with `a + b = c` and `a ≤ c/exp((log c)^τ √(log_2^* c))`. We apply the
abc bound proved in Steps 2–4 of note 04 in the case `α = 1/2` (the abc
consequence of Theorem 2.2 of Pasten–Sepúlveda-Manso established there).
This gives

    log c ≤ exp( C' · (log_3^* R' / log_2^* R') · log R' ),

with `C' = C'(τ, κ)`. Since `R' ≤ R` and `F(u) = (log_3^* u / log_2^* u)·log u`
is bounded on the compact initial range and eventually increasing (note 04,
Step 5), we have `F(R') ≤ C_1 · F(R)` for an absolute `C_1`, so

    log c ≤ exp( C · (log_3^* R / log_2^* R) · log R ),

with `C := C' C_1`. Since `c = H`, this is `(★n)`.  ∎

---

## 4. Remarks

1. **`n = 5` recovers Lemma 2 of note 05.** The case `n = 5` gives
   `|I| = 3`, `|J| = 2`, exactly the setting of note 05.

2. **`n = 4` is not covered here.** For `n = 4`, we would have `|I| = 2`
   and `|J| = 2`. The resulting statement — "`x_1 + x_2` small and `H`
   attained on `{3, 4}`" — is a special case of what note 04 already
   proves: note 04 allows the small pair to be **any** pair `(i, j)`, and
   handles both cases `H` on the pair and `H` on its complement. So the
   new content is `n ≥ 5` (specifically `n ≥ 6`; `n = 5` was note 05).

3. **The structure is uniform in `n`.** The proof of Lemma 3 does not
   depend on `|I|` beyond `|I| ≥ 1`: only the complementary set `J` matters,
   and it always has size 2. This is why the lemma is naturally stated for
   all `n ≥ 5` at once.

4. **General α ∈ (0, 1]. Replacing √(log_2^* H) by (log_2^* H)^α with α ∈ (0, 1] in hypothesis (c), and applying the corresponding α-version of the abc bound from note 04 (which should follow by the same absorption argument, with C_δ = C_δ(α, τ)), should give the same conclusion with C = C(τ, α, κ). We state the case α = 1/2 for concreteness, matching note 05; the general α is not needed for Lemma 3.

5. **Why `|J| = 2` is essential.** The reduction uses the fact that
   `z + x_{j_1} + x_{j_2} = 0` is a **three-term** equation. If `|J| > 2`,
   the complementary sum `Σ_{j∈J} x_j = −z` leads to a `(|J| + 1)`-term
   equation, and one would need the `(|J| + 1)`-term bound — i.e. a
   recursive argument. This is left for future work (see §5).

---

## 5. Open questions

1. **Case `H` attained on `I`.** If `H = |x_i|` for some `i ∈ I`, the
   argument breaks: `z` is still small, but each element of `I` can be as
   large as `H`, and there is no obvious small pair to which the three-term
   abc bound applies. This is the natural next barrier.  The simple
   repartitioning to `H` on the pair side is ruled out by
   `notes/17_H_on_I_obstruction.md` (explicit family, `τ < 1`).

2. **`|J| > 2`.** As noted in Remark 5, the case `|J| ≥ 3` requires a
   recursion through the `|J| + 1`-term bound. Whether such a recursion
   can be closed with the present techniques is unclear.  The simple
   repartitioning to `|J| = 2` is ruled out by
   `notes/18_J_ge_3_recursion.md` (infinite family of `n = 6` examples,
   for each fixed `τ < 1` and large `H`).

3. **Small pair in `n ≥ 5`.** If `y = x_{j_1} + x_{j_2}` is small but `H`
   is attained on `I` (i.e. on the complementary side), then `y` need not
   be coprime to any element of `I`. Two possible workarounds:
   - require **two disjoint small pairs plus an extra coprimality
     hypothesis**.  Disjointness alone does not make the sub-sums
     coprime: if `y = x_i + x_j` and `y' = x_k + x_l` are disjoint and
     `x_m` is the remaining term, then `y + y' = -x_m`, so
     `gcd(y, y') = gcd(y, x_m)`, which need not be `1`;
   - allow non-coprime inputs.  Note that Theorem 1.2 of
     Pasten–Sepúlveda-Manso is stated for coprime `a, b, c`; replacing
     `rad(bc)` by `rad(abc)` does not by itself make it applicable to
     non-coprime triples.
   Both are left for future work.

4. **Comparison with the literature.** For `n = 4`, the sharpest
   unconditional bound is Theorem 1.6 of Pasten–Sepúlveda-Manso. For
   `n ≥ 5`, to the best of our knowledge, no unconditional subexponential
   bound is recorded; Lemma 3 is the first conditional one we are aware of.
   We do not claim priority.

5. **Lean formalization.** Not started. Would depend on note 04, which in
   turn depends on Theorem 2.2 of Pasten–Sepúlveda-Manso.

---

## 6. References

- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083 (Theorem 1.2, Theorem 2.2, Theorem 1.6).
- `04_four_term_weakened.md` (this repository): abc bound in the case
  `α = 1/2`, used in Step 3.
- `05_five_term_weak_triple.md` (this repository): the case `n = 5`,
  recovered by Lemma 3.