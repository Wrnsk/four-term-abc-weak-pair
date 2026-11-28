# 07. Recursion over |J|: a documented failed attempt

**Status:** documented failed attempt. Not a theorem, not a rigorous negative
result.

**Context:** note 06 proves a conditional subexponential bound for the n-term
abc conjecture (n ≥ 5) when there is a partition {1,...,n} = I ⊔ J with
|J| = 2, H attained on J, and the complementary sub-sum z = Σ_{i∈I} x_i
small. The natural question is whether |J| ≥ 3 can be handled by recursion
over |J|.

**Content:** three natural strategies all fail. We record them here so the
same dead ends are not explored twice. We do **not** claim a rigorous
obstruction theorem — only that the natural implications these strategies
rely on are false (with explicit examples), and that we do not see an
alternative.

---

## 0. Setup

Fix n ≥ 6, a partition {1,...,n} = I ⊔ J with |J| = k ≥ 3, and pairwise
coprime non-zero integers x_1, ..., x_n with sum 0. Assume

  (a) z := Σ_{i∈I} x_i ≠ 0,
  (b) H = max_{j∈J} |x_j|,
  (c) |z| ≤ H / exp((log H)^τ (log_2^* H)^α)

for some τ > 0 and α ∈ (0, 1]. (α = 1/2 matches note 04; α = 1 matches
Theorem 1.6 of Pasten–Sepúlveda-Manso.)

---

## 1. Strategy 1: a small pair inside J

**Hope:** if some pair x_{j_1}+x_{j_2} inside J is small relative to H,
apply note 06 to the glued configuration.

**Obstruction:** smallness of z does **not** imply smallness of any pair
inside J.

**Verified example (n = 6).** Take

    J = {101, −111, 5},     I = {7, 11, −13}.

Checks:

- Sum: 101 − 111 + 5 + 7 + 11 − 13 = 0.
- Pairwise coprime: 101 is prime and divides none of the others; 111 = 3·37
  shares no prime factor with 5, 7, 11, 13; the remaining pairs are distinct
  primes. So all 15 pairs are coprime.
- z = 7 + 11 − 13 = 5.
- H = max(101, 111, 5) = 111, attained on x_{j_2} = −111.
- Condition (c) with τ = 1/2, α = 1/2: threshold
  111 / exp((log 111)^{1/2} · √(log_2^*(111))) ≈ 111 / 14.9 ≈ 7.45.
  So |z| = 5 ≤ 7.45, and (c) holds.
- Pair sums inside J: 101 + (−111) = −10, 101 + 5 = 106, −111 + 5 = −106.
  Minimal absolute value is 10, which exceeds 7.45. So no pair inside J
  is small in the sense of (c).

**Conclusion:** the combinatorial implication
"z small and H on J ⇒ some pair in J is small" is false.

---

## 2. Strategy 2: gluing two elements of J

Let J' = J \ {j_1, j_2} and y = x_{j_1} + x_{j_2}. The relation
y + Σ_{j∈J'} x_j + Σ_{i∈I} x_i = 0 is an (n−1)-term equation. Three
invariants of note 06 must be preserved, and all three are lost.

**2.1. H is lost.** If H = |x_{j_1}| or |x_{j_2}|, then after gluing the
maximum over J' ∪ {y} is at most max_{j∈J'} |x_j|, which may be strictly
smaller than H. The new equation does not satisfy (b) with the original H.

**2.2. Coprimality is lost.** In note 06 (Step 1), the argument uses the
identity

    z + x_{j_1} + x_{j_2} = 0                             (*)

which holds **exactly** when |J| = 2. From (*): if p | z and p | x_{j_1},
then p | x_{j_2}, contradicting pairwise coprimality of x_{j_1}, x_{j_2}.

With |J| ≥ 3, the identity becomes

    z + x_{j_1} + x_{j_2} = −Σ_{j∈J'} x_j,               (**)

which is not 0 in general. So if p | y = x_{j_1}+x_{j_2} and
p | x_{j_3} for some j_3 ∈ J', then
p | x_{j_1}+x_{j_2}+x_{j_3}, which is consistent with Σ_J x_j + z = 0.
There is no contradiction. The explicit k = 3 example in §4 shows this
phenomenon concretely: y = −10 shares the factor 5 with x_{j_3} = 5,
even though all original x_j are pairwise coprime.

So y may share a prime factor with elements of J' or of I. The Step 1
argument of note 06 has no analogue.

**2.3. The structure of the small sub-sum changes.** Condition (c) concerns
z, which is preserved. But y is a new element not among the original x_j,
with no reason to be small or large in a controlled way. Even if y happened
to be small, this would be a fresh hypothesis to check, not a consequence
of (c).

**Conclusion:** no controlled reduction from |J| = k to |J| = k − 1.

---

## 3. Strategy 3: direct abc application

Fix j_0 ∈ J, and set S := Σ_{j∈J, j≠j_0} x_j. Then

  x_{j_0} + S = −z,

a signed relation among the three integers x_{j_0}, S, z. If a
consistent sign choice made the three terms all of the same sign pattern
required for an abc triple with c = H, one could apply the three-term
abc bound. We show below that this fails: neither coprimality nor
c = H is guaranteed.

- **Coprimality fails.** As in Strategy 2, gcd(z, x_{j_0}) is not
  automatically 1, since z is a sum of ≥ 3 terms. Indeed, p | z and
  p | x_{j_0} together imply p | S, not a contradiction.

- **c = H is not preserved.** The c-term of this triple is
  max(|x_{j_0}|, |S|, |z|) = max(|x_{j_0}|, |S|) (since |z| is small).
  There is no reason for this maximum to equal H. In note 06, the case
  |J| = 2 gave the sign analysis |x_{j_1}| = |z| + |x_{j_2}|, forcing the
  c-term to be exactly H. With |J| ≥ 3, no such identity is available.

**Conclusion:** the smallness of |z| relative to H does not translate into
smallness of the a-term relative to a c-term equal to H.

---

## 4. Even k = 3 fails

Take k = 3, J = {j_1, j_2, j_3}. Glue j_1 and j_2: y = x_{j_1}+x_{j_2},
J' = {j_3}. The relation y + x_{j_3} = −z is a three-term abc candidate,
but the coprimality obstruction already appears.

**Example (same as §1).** J = {101, −111, 5}, I = {7, 11, −13}. Take
j_1 = 101, j_2 = −111, j_3 = 5, so y = −10. Then

    gcd(y, x_{j_3}) = gcd(−10, 5) = 5,

so y and x_{j_3} are not coprime, even though all original x_j are
pairwise coprime. And y + x_{j_3} = −10 + 5 = −5 = −z, so the three-term
relation holds, but coprimality fails.

**Conclusion:** k = 3 is not easier than k ≥ 4; the obstruction is
structural.

---

## 5. What this means

The recursion over |J| does **not** extend note 06 from |J| = 2 to |J| ≥ 3
by any of the three natural strategies. The obstruction is that the three
key invariants of note 06 — H attained on J, pairwise coprimality of the
resulting abc triple, and controlled smallness of the a-term — are
simultaneously lost under any natural gluing.

This is **not** a rigorous obstruction theorem: it is possible that some
cleverer reduction exists. We record only that the natural attempts fail
and that the implications they rely on are false (with explicit examples).

Possible ways forward (all open):

- **Extra hypotheses.** If one assumes, in addition, that gluing preserves
  coprimality and H-attainment, note 06 applies. These are strong extra
  conditions with no reason to hold "typically".
- **A genuinely new argument.** None currently visible to us.
- **Accept note 06 as the stopping point** for the present technique.

---

## 6. References

- `06_n_term_conditional.md` (this repository): the case |J| = 2.
- `05_five_term_weak_triple.md` (this repository): the case n = 5.
- `04_four_term_weakened.md` (this repository): the quadruple case.
- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083.