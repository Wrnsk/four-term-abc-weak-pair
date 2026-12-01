# 08. The weakened pair condition for general α ∈ [0, 1]

**Status:** draft / informal note. Extends note 04 from α = 1/2 to all
α ∈ [0, 1]. §2 refereed in session 2 (see `notes/09_referee_log.md`); no
gap found. The α = 0 endpoint (no `log_2^*` factor) was added in session 3.

**Depends on:** `04_four_term_weakened.md` (proof technique), and
Pasten–Sepúlveda-Manso, arXiv:2406.05083 (Theorem 2.2, Theorem 1.6).

---

## 1. Statement

For α ∈ [0, 1], replace the hypothesis (W) of note 04 by

    |x_i + x_j|  ≤  H / exp( (log H)^τ · (log_2^* H)^α ).       (W_α)

**Lemma 1_α (weakened pair condition, general α).**
There exist absolute constants κ > 0 (as in Theorem 2.2 of
Pasten–Sepúlveda-Manso) and, for each fixed τ > 0 and α ∈ [0, 1], a
constant C = C(τ, α, κ) > 0 such that the following holds.

Let x_1, x_2, x_3, x_4 be pairwise coprime non-zero integers with
x_1 + x_2 + x_3 + x_4 = 0. Suppose (W_α) holds for some pair (i, j).
Then

    log H  ≤  exp( C · (log_3^* R / log_2^* R) · log R ).       (★_α)

**No uniformity in τ is claimed.** The constant C = C(τ, α, κ) depends on α,
but is bounded on α ∈ [0, 1] (see Remark 2 below). The case α = 1/2
recovers Lemma 1 of note 04; the case α = 1 recovers the shape of
Theorem 1.6 of Pasten–Sepúlveda-Manso, with constant `κ C_1 / τ` instead
of `κ / τ`. The endpoint α = 0 is the weakest hypothesis in this family:
the `log_2^*` factor disappears entirely.

---

## 2. Proof

The structure is identical to note 04; we indicate only the changes.

**Steps 0–2 are unchanged.** The reduction to a three-term equation
(a, b, c) with c = H, pairwise coprime, R' = rad(bc) | R, R' ≥ 2, and the
application of Theorem 2.2, both go through verbatim. We obtain

    log(c/a) / log_2^* c
       ≤  exp( κ · (log_3^* R' / log_2^* R') · log R' ).       (2.2)

**Step 3 (modified).** Hypothesis (W_α) gives

    log(c/a)  ≥  (log c)^τ · (log_2^* c)^α.                    (3_α)

Dividing by log_2^* c:

    (log c)^τ / (log_2^* c)^{1−α}
       ≤  exp( κ · (log_3^* R' / log_2^* R') · log R' ).       (4_α)

**Step 4 (modified).** Let C_0 be as in note 04, Step 4 (so that no
truncation occurs for t ≥ C_0, and log log t > 1, log log_2^* t > 1).
Take logarithms of (4_α) for c ≥ C_0:

    τ · log log c  −  (1−α) · log log_2^* c
       ≤  κ · (log_3^* R' / log_2^* R') · log R' .

Using log log_2^* c = log_3^* c for c ≥ C_0:

    τ · log log c
       ≤  (1−α) · log_3^* c
          + κ · (log_3^* R' / log_2^* R') · log R' .           (5_α)

If α = 1, the first term on the right vanishes, and we immediately get
`log log c ≤ (κ/τ) · (log_3^* R' / log_2^* R') · log R'` for all c ≥ C_0.

If α < 1 (including α = 0, where the coefficient is 1), fix δ := τ/2.
Since log_3^* c = o(log log c), there exists
C_δ = C_δ(τ, α) ≥ C_0 such that for all c ≥ C_δ,

    (1−α) · log_3^* c  ≤  δ · log log c  =  (τ/2) · log log c .

Substituting into (5_α) gives, for c ≥ C_δ,

    (τ/2) · log log c  ≤  κ · (log_3^* R' / log_2^* R') · log R' ,

hence

    log log c  ≤  (2κ/τ) · (log_3^* R' / log_2^* R') · log R' .  (6)

**Step 5 is unchanged.** The function F, the constants c_0, M_0, C_1, and
the comparison F(R') ≤ C_1 F(R) for 2 ≤ R' ≤ R all go through verbatim.
Combining with (6) (or with the α = 1 case above):

    log c  ≤  exp( (2κ C_1 / τ) · F(R) )   if α < 1,
    log c  ≤  exp( (κ C_1 / τ) · F(R) )    if α = 1.

For 2 ≤ c < C_δ, absorb the finite range into the final constant as in
note 04, Step 5(v). This gives (★_α) with

    C := max( 2κ C_1 / τ ,  (log log C_δ) / c_0 )   if α < 1,
    C := max( κ C_1 / τ ,  (log log C_0) / c_0 )    if α = 1.

---

## 3. Remarks

1. **Where α enters.** The only modification is the exponent of
   log_2^* c on the left of (4_α): it is 1−α instead of 1/2. The
   absorption step (5_α) pays (1−α) · log_3^* c instead of
   (1/2) · log_3^* c. After absorption, the constant is 2κ C_1 / τ for
   α ∈ [0, 1) and κ C_1 / τ for α = 1 (no absorption needed), up to the small-c
   absorption term (log log C_δ) / c_0 which may enlarge it. The
   exact final constant is the maximum of the two as stated in the proof.
   So the constant does **not** grow with 1/(1−α); it is either `2κ/τ`
   (a factor 2 over the α = 1 case) or `κ/τ`. This is because the
   absorption step `(1−α) log_3^* c ≤ (τ/2) log log c` loses the same
   factor regardless of the size of 1−α, provided α is bounded away
   from 1 (for α close to 1, the factor 1−α is small, and C_δ can be
   taken closer to C_0).

2. **The endpoint α = 0.** At α = 0 the hypothesis (W_0) is

       |x_i + x_j|  ≤  H / exp( (log H)^τ ),

   which is **not** the trivial condition `|x_i + x_j| ≤ H`: it still
   requires the pair sum to be smaller than `H` by the factor
   `exp(−(log H)^τ)`, a nontrivial subexponential saving (not exponential
   in `H`). In particular, the lemma does not become vacuous at α = 0, and
   the condition remains strictly stronger than the trivial inequality
   |x_i + x_j| ≤ H for H ≥ 2. If (W_0) were trivial, Lemma 1_0 would give
   an unconditional subexponential bound for the four-term abc conjecture,
   which is not known.

   The proof covers α = 0: the absorption inequality becomes
   `log_3^* c ≤ (τ/2) log log c`, which holds for all c ≥ some finite
   C_δ(τ,0) depending only on τ. For α > 0 the coefficient 1−α is smaller,
   so the same C_δ(τ,0) works; hence C_δ(τ,α) ≤ C_δ(τ,0) on α ∈ [0,1], and
   C(τ,α,κ) is bounded on [0,1]. In particular, no divergence occurs as
   α → 0+.

   For α < 0 the same proof still works for each fixed α, but the
   coefficient 1−α grows and C_δ(τ,α) is not bounded as α → −∞; we do not
   claim a uniform version there. The trade-off is quantified in
   `notes/12_alpha_tradeoff.md`: uniformity on a compact interval
   `[−A,1]` holds, but a uniform-in-α version would imply an unconditional
   subexponential bound for abcd.

3. **Consistency with note 04.** Setting α = 1/2 recovers the proof
   structure of note 04 exactly: (4_α) becomes (4) with exponent 1/2,
   (5_α) becomes (5) with factor 1/2. The final constant matches note 04
   up to the choice of the threshold C_0 and the constants c_0, M_0, C_1,
   which are not tracked explicitly. Since these constants are not
   computed in either note, the match is formal.

4. **Consistency with Theorem 1.6 of Pasten–Sepúlveda-Manso.** Setting
   α = 1 recovers the shape of Theorem 1.6 of Pasten–Sepúlveda-Manso,
   with constant κ C_1 / τ instead of κ / τ. The extra factor C_1
   comes from the comparison F(R') ≤ C_1 F(R) and is absorbed into the
   final constant C = C(τ, α, κ), not into κ (which is fixed as
   in Theorem 2.2). We do not track the explicit constant.

5. **Propagation to notes 05 and 06.** The α-generalised abc bound in
   Lemma 1_α can be substituted into Step 3 of notes 05 and 06, giving
   the corresponding α-versions of Lemma 2 and Lemma 3. The proofs are
   literally the same, only the final constant changes. In note 06, the
   hypothesis (c) would need to be restated with (log_2^* H)^α in place
   of √(log_2^* H). We do not write these variants out separately.

---

## 4. Open questions

1. **Effectivity of C_δ(τ, α).** As in note 04, C_δ is not computed.
   For fixed α ∈ [0, 1], an explicit bound on C_δ(τ, α) can be extracted
   from an explicit bound on log_3^* c / log log c, which is routine but
   not carried out here.

2. **Optimality.** Whether the exponent 1−α in (4_α) is optimal, or can
   be replaced by something smaller (allowing larger α without loss), is
   not addressed. The current method gives 1−α directly from the
   absorption step and does not seem improvable within this framework.

3. **Uniformity in α.** The constant C(τ, α, κ) is bounded on α ∈ [0, 1]
   (Remark 2), so a uniform-in-α version of Lemma 1_α could in principle
   be stated. We do not do so, because the α-dependence through C_δ and
   through the factor 2 (α < 1 vs α = 1) would need to be tracked
   explicitly, which we leave for a future revision.

---

## 5. Lean status

The `α`-general theorem is formalized in
`lean/FourTermABC/UniformAlpha.lean`:

- `main_bound_uniform_alpha` — `(★)` for `α ∈ [0,1]`;
- `corollary2_uniform_alpha` — `log H ≪_ε rad^ε` for `α ∈ [0,1]`.

Both are uniform in the quadruple and depend only on the axiom
`theorem_2_2`.

---

## 6. References

- `04_four_term_weakened.md` (this repository): the case α = 1/2.
- `05_five_term_weak_triple.md` (this repository): the case n = 5,
  α = 1/2.
- `06_n_term_conditional.md` (this repository): the case n ≥ 5, α = 1/2.
- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083 (Theorem 1.6, Theorem 2.2).