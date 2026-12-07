# H1_2 falsification: target and barriers

H1_2 is the quadratic radical estimate
\[
  R_{bc}^+=\rad(ab)\le C R^2
\]
for the reduced triple.  It is open and likely false.  This note records
what a disproof would require and why the obvious constructions fail.

## 1. The quotient to make unbounded

On the extremal family
\[
  (1,1,H,-2^a,-3^b),\qquad H=2^a+3^b-2,
\]
the reduced radical is
\[
  R_{bc}^+=\rad(H(H+2)),\qquad R=6\rad(H).
\]
Thus H1_2 would give
\[
  Q(a,b):=\frac{\rad(H+2)}{36\rad(H)}\le C.
\]
A disproof needs an infinite family with `Q(a,b)\to\infty`.

Equivalently: `H=2^a+3^b-2` must be powerful (small radical) while
`H+2=2^a+3^b` has large radical (ideally squarefree).

## 2. Why arbitrary powerful `H` does not suffice

One might try `H=n^2` and use the classical squarefree-values theorem
for `n^2+1`.  But the tuple requires a representation
\[
  H+2=u+v
\]
with `u,v` having small radical, since `R` contains `rad(u)rad(v)`.
If `u,v` are not small-radical, the denominator `R^2` grows and `Q`
does not become large.

The only structured choice is `u=2^a`, `v=3^b`, which returns the URC
family.  Thus arbitrary `H=n^2` does not embed into H1_2.

## 3. The exponential Diophantine route is invalid

A tempting sufficient construction would be an infinite family of
solutions of
\[
  n^2+2=2^a+3^b, \tag{54.1}
\]
with `H=n^2` and `H+2=2^a+3^b`.  This would give
\[
  Q=\frac{\rad(n^2+2)}{36n},
\]
and if `2^a+3^b` were squarefree, `Q\gg n\to\infty`.

However, (54.1) **cannot** produce a valid tuple.  Reducing modulo 3:

- if `3\nmid n`, then `n^2+2\equiv 0\pmod3`;
- if `3\mid n`, then `n^2+2\equiv 2\pmod3`;
- while `2^a+3^b\equiv 2^a\in\{1,2\}\pmod3`.

The only consistent case is `3\mid n` and `a` odd.  Hence every
solution of (54.1) has `3\mid n`, so `H=n^2` is divisible by 3, while
the tuple term `-3^b` is also divisible by 3.  The tuple
`(1,1,H,-2^a,-3^b)` is therefore **not pairwise coprime**, and H1_2
does not apply to it.

Indeed, (54.1) has the infinite family
\[
  n=3^k,\qquad a=1,\qquad b=2k,
\]
because `(3^k)^2+2=2+3^{2k}`.  But these are exactly the invalid
tuples: `H=3^{2k}` shares the prime 3 with `3^{2k}`.

Thus the square-family route is dead.  A valid construction must use
`u,v` coprime to `H`; with `u=2^a`, `v=3^b` and `H=n^2`, the
coprimality fails automatically.

\begin{proposition}
There is no pairwise coprime tuple of the form
\[
  (1,1,n^2,-2^a,-3^b),\qquad a,b\ge1,
\]
whose sum is zero.
\end{proposition}

\begin{proof}
The sum condition is `n^2+2=2^a+3^b`.  Modulo 3, if `3\nmid n` then
the left side is `0`, while the right side is `1` or `2`; if `3\mid n`
then the left side is `2`, and the right side is `2` only when `a` is
odd.  Hence every solution has `3\mid n`.  But then `H=n^2` is
divisible by 3, and the term `-3^b` is also divisible by 3, so the
tuple is not pairwise coprime.
\end{proof}

In particular, no square `H` can occur in the `2`-`3` URC family at
all.  The infinite family `n=3^k`, `a=1`, `b=2k` is the boundary case
of this obstruction, not a counterexample.

The proposition leaves only odd perfect powers.  If `H=p^k` with
`k>=2`, then:

- `k` cannot be even (then `H` is a square);
- if `a` is odd, then `3|H`, so `p=3`, and `H` shares 3 with `3^b`;
- if `a` is even, then `H=p^k\equiv 2\pmod3`, hence `p\equiv2\pmod3`
  and `k` is odd.

So a perfect-power counterexample would have to be
\[
  H=p^{2m+1},\qquad p\ge5,\quad p\equiv2\pmod3,
\]
and satisfy `p^{2m+1}+2=2^a+3^b` with `a` even.  No such infinite
family is known; for fixed `p` the equation is an `S`-unit equation
and has only finitely many solutions.  This is the remaining
perfect-power route, and it is not currently constructive.

## 4. The CRT route

Force `p^2\mid H` for many primes `p` via congruences
\[
  2^a+3^b\equiv 2\pmod{p^2}.
\]
The periods of `2^a` and `3^b` modulo `p^2` are of size `p^2`, so
producing a congruence modulo a large modulus `M` forces
`a,b\gg M`.  Then
\[
  H\approx 2^a+3^b\approx \exp(M),
\]
while the forced square divisor is only `M`.  Hence `\rad(H)` is at
most `H/M`, not `H^{1-\varepsilon}`.  This is the CRT size mismatch of
note 48.

## 5. What would count as progress

- A valid infinite family with `H` powerful, `H+2=u+v`, and `u,v`
  **coprime to H** with small radicals: would refute H1_2.
- A proof that `Q(a,b)` is unbounded on the URC family by a different
  construction: same.
- A uniform S-unit radical-ratio theorem: would prove H1_2 (unlikely).

At present none of these is available.  H1_2 remains a wall; the
falsification route is blocked by squarefree values, and the proof
route is blocked by the absence of a uniform radical-ratio theorem.

## 6. Computational check and its correction

The script `computations/search_n2_2_3b.py` searches (54.1).  The
initial run restricted to `b` odd and missed the infinite family
`n=3^k, a=1, b=2k`.  That family is real, but **invalid for H1_2**:
it has `H=n^2=3^{2k}`, which shares the prime 3 with the term `3^{2k}`.

Thus the computational check confirms the obstruction rather than
producing a counterexample: every solution of (54.1) has `3|n`, so the
corresponding tuple is not pairwise coprime.

The existing Q records (`computations/results_H1_2_large.txt`) give
`Q≈793` at `(a,b)=(18,13)` and `Q≈4335` at `(300,180)`; the slow
growth is consistent with the heuristic that `Q` may be unbounded, but
a finite record proves nothing.

## 7. Cubic `H`

For a cube `H=p^3`, mod 9 forces `p=2 mod 3`, `H=8 mod 9`, hence
`a=0 mod 6`.  The script
`computations/search_cube_H_2_3.py` searches `H=2^a+3^b-2` for
`a,b<=2000` with cube-residue filters modulo `7*13*19`; it finds no
cubic `H`.  This is only numerical evidence; it does not exclude cubes
for larger exponents, and it says nothing about higher odd powers.

## 8. Fifth powers

The script `computations/search_fifth_H_2_3.py` searches for a fifth
power `H` with `a,b<=500`; it finds none.  Again, this is numerical
only.  Together with the cube search, it gives mild evidence that
perfect-power `H` is rare, but no proof.

## 9. Larger prime exponents

Composite exponents reduce to prime ones (a `k`-th power with `k`
composite is also a `p`-th power for some prime `p|k`).  The general
script `computations/search_kth_H_2_3.py` was run for the remaining
small prime exponent:

- `k=3`: none for `a,b<=2000`;
- `k=5`: none for `a,b<=500`;
- `k=7`: none for `a,b<=500`;
- `k=11`: none for `a,b<=500`.

This is still only numerical evidence, but it covers all prime
exponents up to 11 in these ranges.

## 11. Modular no-go for prime exponents coprime to 6

The cube dichotomy used that cubes mod 7 form the proper subgroup
`{0,±1}`.  For a prime `q≠3`, the map `x↦x^q` is an automorphism of
`(ℤ/7)^*` and `(ℤ/9)^*` whenever `gcd(q,6)=1`, so mod 7 and mod 9 give
no restriction.

One can instead take a prime `ℓ≡1 mod q`; then `q`-th powers mod `ℓ`
form a proper subgroup, and `H` must lie in it.  A brute-force check
for `q=5,7,11` up to `ℓ≤120` finds **no single modulus** eliminating
all pairs `(a,b)` with `a` even, and **no pair of moduli** eliminating
all pairs (checking combined residue classes).

If `H≡0 mod ℓ`, then `ℓ|p`, so `p=ℓ` and the equation is a
fixed-`S`-unit problem (finite).  Otherwise the residue condition is
necessary but not contradictory.  Thus the modular approach does not
give a no-perfect-power theorem, even for small prime exponents.

## 10. A structural restriction for cubes

For `H=p^3`, the congruences give more than the search filter:

- mod 9 forces `a=0 mod 6`;
- mod 7: `2^a=1`, so `H=3^b-1 mod 7`; the cubes mod 7 are
  `{0,1,6}`, and `3^b-1` is a cube only for `b=0` or `2 mod 6`.

If `b=0 mod 6`, then `H=0 mod 7`, hence `7|p` and `p=7`.  The
equation `7^{3m}=2^a+3^b-2` is then a fixed-`S`-unit equation
(`S={2,3,7}`), hence has only finitely many solutions by Evertse.
Therefore any **infinite** cubic family must have `b=2 mod 6` and
`p≠7`.

The cube search now restricts to `b=2 mod 6` and finds no cubic `H`
for `a,b<=5000`.  This is still numerical, but the `b=0 mod 6` branch
is now structurally finite.

