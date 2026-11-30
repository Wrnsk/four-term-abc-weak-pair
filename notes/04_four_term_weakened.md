# 04. A weakened pair condition for the four-term abc conjecture

**Status:** draft / informal note. §1 and §3 refereed (see `notes/09_referee_log.md`);
numerical check of `(W)` vs Theorem 1.6 in `computations/check_W_vs_Thm16.py`.
Not yet formalized in Lean.
**Depends on:** Pasten–Sepúlveda-Manso, *On the abc and the abcd conjectures*, arXiv:2406.05083 (Lemma 2.1, Theorem 2.2, Theorem 1.6).

---

## 1. Notation and conventions

For a non-zero integer `n`, let `rad(n)` be its squarefree kernel. We write
`log_k` for the k-th iterated logarithm, and
`log_k^*(t) = log_k(t)` unless this is undefined or `< 1`, in which case `log_k^*(t) = 1`
(the same convention as in Pasten–Sepúlveda-Manso). In particular
`log_2^* = log^* ∘ log` and `log_3^* = log^* ∘ log_2^*`.

**Equivalent form.** The truncation convention is equivalent to
`log_k^*(t) = max( log_k(t), 1 )` for `t > 0`, with the convention
`log_k(t) = −∞` when `log_k(t)` is undefined (i.e. when some inner iterated
logarithm is `≤ 0`). In this form, each `log_k^*` is manifestly continuous
and `≥ 1` on `(0, ∞)`: it agrees with the continuous increasing function
`log_k` on the region `log_k ≥ 1`, with the constant `1` on the region
`log_k ≤ 1` (or undefined), and the two pieces match continuously at the
unique threshold where `log_k = 1`.

**Consistency of the two truncation readings.** The paper defines `log_k^*`
by truncating the final value `log_k(t)`, not by truncating at every
iteration. The identities `log_2^* = log^* ∘ log` and
`log_3^* = log^* ∘ log_2^*` above could suggest the latter reading. The two
readings define the same function: if
`T_k(t) := max(log_k(t), 1)` for `k ≥ 1` (with `log_k(t) = −∞` when
undefined) and `U_0(t) := t`, `U_k(t) := log^*(U_{k-1}(t))`, then
`U_k = T_k` for every `k ≥ 1` (the base case is
`U_1 = max(log t, 1) = T_1`; `U_0 = t` is not truncated), because
`max(max(x, 1), 1) = max(x, 1)`. Hence the constant `κ` of
Theorem 2.2 is the same under either convention; there is no constant
mismatch in Step 2. (The elementary induction is written out in
`notes/09_referee_log.md`, §1.)

For a quadruple of non-zero pairwise coprime integers `x_1, x_2, x_3, x_4`
with `x_1 + x_2 + x_3 + x_4 = 0`, we set

- `H = max_j |x_j|`,
- `R = rad(x_1 x_2 x_3 x_4)`.

Since `H ≥ 2` (except in the trivial case `H = 1`), we have `R ≥ 2`.

---

## 2. Main result

**Lemma 1 (weakened pair condition for abcd).**
There exist absolute constants `κ > 0` (the same as in Theorem 2.2 of
Pasten–Sepúlveda-Manso) and, for each fixed `τ > 0`, a constant
`C = C(τ, κ) > 0` such that the following holds.

Let `x_1, x_2, x_3, x_4` be pairwise coprime non-zero integers with
`x_1 + x_2 + x_3 + x_4 = 0`. Suppose that for some `τ > 0` there exist
`i < j` such that

```
|x_i + x_j|  ≤  H / exp( (log H)^τ · √(log_2^* H) ).        (W)
```

Then

```
log H  ≤  exp( C · (log_3^* R / log_2^* R) · log R ).          (★)
```

In particular, if `τ > 0` is fixed, then `log H ≪_ε rad(x_1 x_2 x_3 x_4)^ε`
for every `ε > 0`. **No uniformity in `τ` is claimed**: `C(τ, κ) → ∞` as
`τ → 0`.

---

## 3. Proof

**Step 0 — Trivial case.**
If `H = 1`, then `log H = 0` and `(★)` is trivial. Hence assume `H ≥ 2`,
so in particular `R ≥ 2`.

**Step 1 — Reduction to a three-term equation.**
Let `(i, j)` be the pair from `(W)`; after relabelling assume `(i, j) = (1, 2)`
and set `y = x_1 + x_2`. Then `y ≠ 0`: if `y = 0`, then `x_1 = −x_2` and
pairwise coprimality forces `|x_1| = 1`; similarly `x_3 + x_4 = 0` forces
`|x_3| = 1`, hence `H = 1`, contradiction with `H ≥ 2`.

Since `H ≥ 2`, we have `(log H)^τ √(log_2^* H) > 0`, so
`exp((log H)^τ √(log_2^* H)) > 1`, and `(W)` gives `|y| < H`.
We split into two cases.

*Case A: `H = |x_1|` or `H = |x_2|`.* WLOG `H = |x_1|` (swap indices 1,2
if needed). From `y = x_1 + x_2`, i.e. `x_1 = y − x_2`, and `|y| < H`,
the integers `x_1` and `x_2` have opposite signs (otherwise
`|y| = |x_1| + |x_2| ≥ H`). If `|x_2| ≥ |x_1| = H`, then `|x_2| = H`
and `y = 0`, contradiction; hence `|x_2| < |x_1|`, and therefore
`|x_1| = |y| + |x_2|`.

Define `(a, b, c) := (|y|, |x_2|, |x_1|)`. Then:
- `a, b, c > 0` and `a + b = c = H`;
- `gcd(a, b) = gcd(y, x_2) = gcd(x_1, x_2) = 1`,
  `gcd(a, c) = gcd(y, x_1) = gcd(x_2, x_1) = 1`,
  `gcd(b, c) = gcd(x_2, x_1) = 1` — pairwise coprime;
- `R' := rad(bc) = rad(x_1 x_2)`. Since the `x_j` are pairwise coprime,
  `R = rad(x_1 x_2) · rad(x_3 x_4)` with coprime factors, hence `R' | R`
  and in particular `R' ≤ R`;
- `R' ≥ 2`: indeed `c = H ≥ 2`, so `rad(c) ≥ 2`, and
  `R' = rad(bc) ≥ rad(c) ≥ 2`.

*Case B: `H = |x_3|` or `H = |x_4|`.* WLOG `H = |x_3|` (swap indices 3,4
if needed). From `y = −(x_3 + x_4)` we get `x_3 + x_4 = −y` with
`|x_3 + x_4| = |y| < H = |x_3|`. If `x_3, x_4` had the same sign, then
`|x_3 + x_4| = |x_3| + |x_4| ≥ |x_3| = H`, contradiction; hence they have
opposite signs. If `|x_4| ≥ |x_3| = H`, then `|x_4| = H` and
`|x_3 + x_4| = ||x_3| − |x_4|| = 0`, contradicting `|y| > 0`. Hence
`|x_4| < |x_3|`, and with opposite signs we get
`|x_3 + x_4| = |x_3| − |x_4|`, i.e. `|x_3| = |y| + |x_4|`.

Define `(a, b, c) := (|y|, |x_4|, |x_3|)`. Then:
- `a + b = |y| + |x_4| = |x_3| = c = H`, and `a, b, c > 0`;
- `gcd(y, x_3) = gcd(−(x_3 + x_4), x_3) = gcd(x_4, x_3) = 1`,
  `gcd(y, x_4) = gcd(x_3, x_4) = 1`, `gcd(x_3, x_4) = 1` — pairwise coprime;
- `R' := rad(bc) = rad(x_3 x_4) | R`, hence `R' ≤ R`;
- `R' ≥ 2` as in Case A.

**Step 2 — Apply Theorem 2.2.**
In either case, `(a, b, c)` is a triple of pairwise coprime positive integers
with `a + b = c`. The cited Theorem 2.2 (equation (2.1) of
Pasten–Sepúlveda-Manso) reads exactly
`log(c/a) / log_2^* c ≤ exp(κ · (log_3^* rad(bc) / log_2^* rad(bc)) · log rad(bc))`
with the **same** constant `κ` and the **same** truncation convention for
`log_k^*` as fixed in §1; it imposes no ordering condition on `a, b, c`.
Applying it to our triple with `R' = rad(bc)`:

```
log(c/a) / log_2^* c
   ≤  exp( κ · (log_3^* R' / log_2^* R') · log R' ).           (2.2)
```

**Step 3 — Use the weakened pair assumption.**
By `(W)` and `c = H`, `a = |y|`,

```
log(c/a)  ≥  (log c)^τ · √(log_2^* c).                        (3)
```

(Indeed, `(W)` gives `c/a ≥ exp((log c)^τ √(log_2^* c))`; taking
logarithms yields `(3)`. This is a direct consequence of `(W)`; in
particular no separate treatment of small `a` — e.g. `a = 1` — is needed.)

Dividing `(3)` by `log_2^* c` and combining with `(2.2)`:

```
(log c)^τ / √(log_2^* c)
   ≤  exp( κ · (log_3^* R' / log_2^* R') · log R' ).           (4)
```

**Step 4 — Absorb the iterated-logarithm factor.**
Fix `C_0 > 0` large enough that for all `t ≥ C_0` the following hold
strictly: `log log t > 1`, `log log_2^* t > 1`, and `log_2^* t > 1`
(so that no truncation in `log_k^*` activates for arguments `≥ C_0`).
For instance, `C_0 := e^{e^{e^{e^e}}}` suffices; then
`log C_0 = e^{e^{e^e}} > e`, so `log log C_0 > 1 > 0`. For `t ≥ C_0`
we then have `log_2^* t ≥ 1` and `log log_2^* t = log_3^* t`
**with no truncation**.

Take logarithms of `(4)` for `c ≥ C_0`:

```
τ · log log c  −  (1/2) · log log_2^* c
   ≤  κ · (log_3^* R' / log_2^* R') · log R' .
```

Since `log log_2^* c = log_3^* c` for `c ≥ C_0`, we get

```
τ · log log c
   ≤  (1/2) · log_3^* c
      + κ · (log_3^* R' / log_2^* R') · log R' .               (5)
```

Now `log_3^* c = o(log log c)` as `c → ∞`. Fix `δ := τ/2`. There exists
`C_δ ≥ C_0` such that for every `c ≥ C_δ`,

```
(1/2) · log_3^* c  ≤  δ · log log c  =  (τ/2) · log log c .
```

Substituting into `(5)` gives, for `c ≥ C_δ`,

```
(τ/2) · log log c  ≤  κ · (log_3^* R' / log_2^* R') · log R' ,
```

hence

```
log log c  ≤  (2κ/τ) · (log_3^* R' / log_2^* R') · log R' .    (6)
```

**Step 5 — Replace `R'` by `R` and conclude.**
Define `F(u) := (log_3^* u / log_2^* u) · log u` for `u ≥ 2`.

*(i) Positivity and continuity.* For `u ≥ 2`, all three factors
`log_3^* u`, `log_2^* u`, `log u` are positive: `log_2^* u ≥ 1` and
`log_3^* u ≥ 1` by the truncation convention, and `log u ≥ log 2 > 0`.
Hence `F(u) > 0`. Moreover, `F` is continuous on `[2, ∞)`: by the
equivalent form `log_k^* = max(log_k, 1)` established in §1, each
`log_k^*` is continuous and `≥ 1` on `(0, ∞)`, and `log u` is continuous
and positive on `[2, ∞)`; a ratio of continuous positive functions is
continuous. In particular, continuity at the individual truncation
thresholds `u = e^e`, `e^{e^e}`, `e^{e^{e^e}}`, … is automatic and does
not need to be checked point by point.

*(ii) Eventual monotonicity.* Define, **as a standalone function on
`(1, ∞)`**,

```
g(t)  :=  t · (log log t) / (log t) .
```

For `t > 1`, differentiating,

```
g'(t)  =  [ log log t · (log t − 1) + 1 ] / (log t)^2 .
```

The numerator is positive: if `t ≥ e`, then `log log t ≥ 0` and
`log t − 1 ≥ 0`, so the product is `≥ 0` and the numerator is `≥ 1`; if
`1 < t < e`, then `log log t < 0` and `log t − 1 < 0`, so the product is
`> 0` and the numerator is again `> 0`. Hence `g'(t) > 0` for all `t > 1`,
i.e. `g` is strictly increasing on `(1, ∞)`.

Now for `u ≥ C_0` (no truncation), with `t = log u ≥ log C_0 > 1`, we have
`log_2 u = log t`, `log_3 u = log log t`, so **on this range**
`F(u) = g(log u)` exactly. Since `g` is increasing on `(1, ∞)` and
`u ↦ log u` is increasing, `F` is strictly increasing on `[C_0, ∞)`.
Set `u_0 := C_0`; then `F` is increasing on `[u_0, ∞)`.

*(iii) Constants.* Define

```
c_0 := min_{u ∈ [2, u_0]} F(u) > 0 ,      M_0 := max_{u ∈ [2, u_0]} F(u) ,
```

which are well-defined and positive by (i) (continuity of a positive
function on a compact interval). From (i) and (ii): for `u ∈ [2, u_0]`,
`F(u) ≥ c_0` by definition; for `u ≥ u_0`, `F` is increasing, so
`F(u) ≥ F(u_0) ≥ c_0`. Hence **`F(u) ≥ c_0` for all `u ≥ 2`**.

*(iv) Comparison.* Set `C_1 := max(1, M_0 / c_0)`. For `2 ≤ R' ≤ R`:

- If `R ≥ u_0`:
  - if `R' ≥ u_0`, then `F(R') ≤ F(R)` by monotonicity on `[u_0, ∞)`,
    hence `F(R') ≤ F(R) ≤ C_1 F(R)`;
  - if `R' < u_0`, then `F(R') ≤ M_0 = (M_0/c_0) · c_0
    ≤ (M_0/c_0) · F(R) ≤ C_1 F(R)`.
- If `R < u_0`: then `R' ≤ R < u_0`, so `F(R') ≤ M_0` and, by (iii),
  `F(R) ≥ c_0`, giving `F(R') ≤ C_1 F(R)`.

Hence for all `2 ≤ R' ≤ R`:

```
F(R')  ≤  C_1 · F(R).                                          (7)
```

*(v) Conclusion.* Combining `(6)` and `(7)`, for `c ≥ C_δ`:

```
log c  ≤  exp( (2κ C_1 / τ) · F(R) ) .
```

For `2 ≤ c < C_δ`, we have `log c ≤ log C_δ`. Since
`log log C_δ > 0` (because `C_δ ≥ C_0`, and `log log C_0 > 0` as noted in
Step 4), we can write `log C_δ = exp(log log C_δ)`; and, by (iii),
`F(R) ≥ c_0 > 0`, so `exp(C · F(R)) ≥ exp(C · c_0)`. Choose

```
C := max( 2κ C_1 / τ ,  (log log C_δ) / c_0 ).
```

Then for `2 ≤ c < C_δ`:

```
log c  ≤  log C_δ  =  exp(log log C_δ)  ≤  exp(C · c_0)  ≤  exp(C · F(R)),
```

and for `c ≥ C_δ` the same holds with `C ≥ 2κ C_1 / τ` (using `F(R) > 0`).
This gives `(★)`.  ∎

**Corollary 2 (subexponential form).** Under the hypotheses of Lemma 1, for
every `ε > 0` there is `K_ε = K(ε, τ, κ) > 0` such that

```
log H  ≤  K_ε · rad(x_1 x_2 x_3 x_4)^ε .                        (8)
```

*Proof.* Let `C` be the constant in `(★)` and put
`Φ(u) := (log_3^* u / log_2^* u) · log u`, so that `(★)` reads
`log H ≤ exp(C Φ(R))`. As `u → ∞`, `log_3^* u / log_2^* u → 0`: for large
`u` both truncations are inactive, and
`log_3 u / log_2 u = log log log u / log log u → 0`; for bounded `u` the
ratio is bounded. Choose `R_ε ≥ 2` such that
`C · log_3^* u / log_2^* u ≤ ε` for all `u ≥ R_ε`. Then for `R ≥ R_ε`,

```
exp(C Φ(R))  =  R^{C · log_3^* R / log_2^* R}  ≤  R^ε .
```

On the compact interval `[2, R_ε]` the function `Φ` is continuous (Step
5(i)), hence bounded by some `M_ε`. Thus for `2 ≤ R ≤ R_ε`,

```
log H  ≤  exp(C M_ε)  ≤  exp(C M_ε) · R^ε
```

(the last inequality because `R ≥ 1`). Taking
`K_ε := exp(C M_ε)` gives `(8)`.  ∎

---

## 4. Remarks and comparison with Theorem 1.6

1. **The gain.** Theorem 1.6 of Pasten–Sepúlveda-Manso requires
   `min_{i<j} |x_i + x_j| ≤ H / exp((log H)^τ · log_2^* H)`. Our hypothesis
   `(W)` replaces `log_2^* H` by `√(log_2^* H)`, which is *strictly weaker*
   (since `√(log_2^* H) ≪ log_2^* H` as `H → ∞`). The class of quadruples
   satisfying `(W)` strictly contains the class satisfying the hypothesis of
   Theorem 1.6.

   *A precision on the quantifier “for some `τ`”.* Both Lemma 1 and Theorem
   1.6 are stated with the hypothesis “for some `τ > 0`”. For a fixed `τ`,
   the class `(W)_τ` strictly contains the class `T_τ` of Theorem 1.6; an
   explicit fixed-`τ` separator is `(1, 3, 31, −35)`, `H = 35`, `m = 4`,
   with `τ = 1/2`. For the union over all `τ > 0`, the separation is
   narrower but still non-empty. For `H > e` (in particular in the gap,
   where `H > e^e`), the right-hand sides are decreasing in `τ` and tend,
   as `τ → 0+`, to `H/exp(log_2^* H)` and `H/exp(√(log_2^* H))`
   respectively. Hence, in this range, a quadruple is outside Theorem 1.6
   for every `τ > 0` iff `m ≥ H/exp(log_2^* H)` (equality already fails for
   every `τ > 0`), and it satisfies `(W)` for some `τ > 0` iff
   `m < H/exp(√(log_2^* H))`, where `m := min_{i<j} |x_i + x_j|`. The
   interval between the two thresholds is non-empty exactly when
   `log_2^* H > 1` (i.e. `H > e^e`). The smallest `H > e^e` for which an
   admissible example in the gap exists is `H = 25`; e.g.
   `(1, 7, 17, −25)` has
   `m = 8` and
   `H/exp(log_2^* H) = 7.766… < 8 < 8.479… = H/exp(√(log_2^* H))`.
   It satisfies `(W)` for `τ = 0.02` and fails Theorem 1.6 for every
   `τ > 0`. See `computations/check_W_vs_Thm16.py` and §5.4.

2. **The price.** The constant in the exponent degrades from `κ/τ`
   (Theorem 1.6) to roughly `2κ C_1/τ`. The conclusion `(★)` remains
   **subexponential** and of the same shape; only the implied constant
   changes. In particular the corollary `log H ≪_ε R^ε` is unaffected.

3. **No modification of Theorem 2.2.** Theorem 2.2 is used as a black box,
   in its published form `rad(bc)` (not `rad(abc)`), with the same `κ` and
   the same truncation convention; no ordering condition on `a, b, c` is
   required. The loss `√(log_2^* c)` in `(4)` is absorbed by the elementary
   inequality `log_3^* c = o(log log c)` in Step 4.

4. **On the reduction (Step 1).** The case split (A vs B) makes explicit what
   the proof of Theorem 1.6 of Pasten–Sepúlveda-Manso does implicitly. The
   key point: the pair producing the small sum is the same pair that
   produces the triple `(a, b, c)` — in Case A it is `(|y|, |x_2|, |x_1|)`,
   in Case B it is `(|y|, |x_4|, |x_3|)`. An earlier draft incorrectly used
   `(y, x_3, x_4)`; that reduction is not valid in general.

5. **On the function `F`.** In Step 5, `F(u) = o(log u)` (since
   `log_3^* u / log_2^* u → 0`), but `F(u) → ∞` (since
   `F(u) ≥ log u / log_2^* u → ∞`). Eventual monotonicity is proved by
   differentiating `g(t) = t · log log t / log t` on `(1, ∞)`; the identity
   `F(e^t) = g(t)` is used **only** for `t ≥ log C_0`, where no truncation
   occurs. Continuity of `F` is immediate from the equivalent form
   `log_k^* = max(log_k, 1)`. The constants `u_0, c_0, M_0, C_1` are defined
   but not computed; they are absolute and effective, but we do not need
   their values.

---

## 5. Open questions / caveats

1. **Can the constant be improved back to `κ/τ`?** Probably not with this
   argument: the factor `√(log_2^* c)` genuinely enters at `(4)`, and the
   absorption step `(1/2) log_3^* c ≤ (τ/2) log log c` loses a factor `2`.

2. **Explicit threshold `C_δ`.** No explicit value of `C_δ` is computed, so
   the write-up does not give effective constants. The argument is effective
   *in principle*: every ingredient (Theorem 2.2, the limit
   `log_3^* c = o(log log c)`, the compact-interval constants) can be made
   explicit. No effectivity is claimed.

3. **Lean formalization.** Only the coprimality lemma from Step 1 is
   formalized (`lean/FourTermABC/Basic.lean`; the project compiles). The
   proof uses only elementary inequalities plus Theorem 2.2 as a black box;
   a Lean formalization of Lemma 1 would require axiomatizing Theorem 2.2
   and proving the reduction.

4. **Numerical verification (done).** `computations/check_W_vs_Thm16.py`
   (80-digit `Decimal` arithmetic) verifies explicit separators. The
   smallest `H` for an admissible example in the gap
   `H/exp(log_2^* H) < m < H/exp(√(log_2^* H))` is `H = 25`, attained,
   e.g., by `(1, 7, 17, −25)`, `m = 8`: it satisfies `(W)` for
   `τ = 0.02`, while Theorem 1.6 fails for *every* `τ > 0`. A fixed-`τ`
   separator is
   `(1, 3, 31, −35)`, `H = 35`, `m = 4`, which satisfies `(W)_{1/2}` but not
   `T_{1/2}`. The script also checks a large fixed-`τ = 1/2` example
   `(1, 999999, 4005000001, −4006000001)`, `H ≈ 4·10^9`, `m = 10^6`, so
   the gap is not a small-`H` artifact. An exhaustive search over
   `|x_i| ≤ 25` shows that `H = 25` is minimal for the gap. Conclusion: the
   weakening is genuine, not fictitious. The script also checks the Step-1
   reduction on each example (it produces `(a,b,c)` with `a+b=c=H` and
   `R' = rad(bc) | R`).

5. **Generalization to `n ≥ 5`.** Same strategy: assume some sub-sum is
   small, reduce to `n−1`, absorb the iterated-logarithmic loss. `n = 5` is
   the natural next target.

6. **Edge cases explicitly covered.**
   - `H = 1`: handled in Step 0; `(W)` is not used before this.
   - `H = 2` and `log_2^* H = 1`: `(W)` is well-defined; Step 1 is valid;
     `R ≥ 2` because `H ≥ 2`; Theorem 2.2 is applied to the resulting
     triple, which satisfies `R' ≥ 2`. (In fact no admissible quadruple has
     `H = 2`: pairwise coprimality allows at most one even entry, and a
     zero sum then forces all four entries to be odd, so `H` is odd. The
     case is vacuous but harmless.)
   - `c = 2` (so `log log c < 0`): the range `c < C_δ` is absorbed into the
     final constant; the identity `log log_2^* c = log_3^* c` is never used
     for such `c`. The split `c < C_δ` vs `c ≥ C_δ` is inclusive at
     `c = C_δ` on the second branch, which is fine.
   - `a = 1`: `(3)` is a direct consequence of `(W)`; no separate treatment
     needed.
   - `R' = 1`: impossible when `H ≥ 2`, since `c = H ≥ 2` gives
     `R' = rad(bc) ≥ rad(c) ≥ 2`.
   - `R = 2`, `R' = 2` (minimal values): `F(R') ≤ C_1 F(R)` holds by
     Step 5(iv); `c_0, M_0, C_1` are well-defined absolute constants.
   - `R < u_0` vs `R ≥ u_0`, `R' < u_0` vs `R' ≥ u_0`: all four
     combinations are covered in Step 5(iv).
   - Truncation points `u = e^e, e^{e^e}, …`: continuity of `F` there is
     immediate from the equivalent form `log_k^* = max(log_k, 1)`, not
     checked point by point.

7. **Uniformity in `τ`.** No uniformity is claimed: `C_δ → ∞` as `τ → 0`,
   hence `C(τ, κ) → ∞` as `τ → 0`.

---

## 6. References

- H. Pasten, R. Sepúlveda-Manso, *On the abc and the abcd conjectures*,
  arXiv:2406.05083.
- H. Pasten, *The largest prime factor of n² + 1 and improvements on
  subexponential ABC*, Invent. Math. 236 (2024), no. 1, 373–385.
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear
  form in logarithms of algebraic numbers. II*, Izv. Math. 64 (2000),
  no. 6, 1217–1269.