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

## 3. The exponential Diophantine route

A sufficient (not necessary) construction would be an infinite family
of solutions of
\[
  n^2+2=2^a+3^b. \tag{54.1}
\]
Then `H=n^2` is powerful, `H+2=2^a+3^b`, and if `2^a+3^b` is squarefree
along the family, then
\[
  Q=\frac{\rad(n^2+2)}{36n}\gg n\to\infty.
\]
So (54.1) with squarefree values would refute H1_2.

But (54.1) is a generalized Ramanujan--Nagell equation.  For fixed
`b` it is finite by the classical theory; uniformly in `a,b` no
infinite family is known.  The small solution
`9+2=8+3` (`n=3`, `a=3`, `b=1`) is not a family.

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

- An infinite family of (54.1) with `2^a+3^b` squarefree: would refute
  H1_2.
- A proof that `Q(a,b)` is unbounded on the URC family by a different
  construction: same.
- A uniform S-unit radical-ratio theorem: would prove H1_2 (unlikely).

At present none of these is available.  H1_2 remains a wall; the
falsification route is blocked by squarefree values, and the proof
route is blocked by the absence of a uniform radical-ratio theorem.

## 6. Computational check of (54.1)

The script `computations/search_n2_2_3b.py` searches (54.1).  The
necessary congruences are:

- `3 | n` and `a` odd (mod 3);
- `n` odd and `b` odd (mod 8);
- for `b >= 2`, `a = 1 mod 6` (mod 9);
- for `b = 1`, `a = 3 mod 6`.

Searching `a,b <= 5000` gives no solutions with `b >= 2`; the only
solution with `b = 1` in range is the small case
`n=3, a=3, b=1` (`9+2=8+3`).  This is consistent with the expectation
that (54.1) has only finitely many solutions, but it is not a proof.

The existing Q records (`computations/results_H1_2_large.txt`) give
`Q≈793` at `(a,b)=(18,13)` and `Q≈4335` at `(300,180)`; the slow
growth is consistent with the heuristic that `Q` may be unbounded, but
a finite record proves nothing.
