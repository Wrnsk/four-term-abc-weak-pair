# Project P: perfect powers in the 2-3 family

## 1. Problem

Find all solutions of
\[
  2^a+3^b-2=p^k,\qquad a,b\ge1,\ k\ge2,
\]
with `p` prime and `p` coprime to 6.  Equivalently, `H=2^a+3^b-2`
is a perfect power.

A solution gives a powerful `H` and hence a candidate for a large
`Q=rad(H+2)/(36 rad(H))` in the URC family.  Conversely, a proof that
no such `H` exists would rule out the natural perfect-power route to
refuting H1_2.

## 2. Known structural results

### Squares

There is no solution with `k=2`: modulo 3 forces `3|n` when `H=n^2`,
but then `H` shares 3 with the term `3^b`, so the tuple is not
pairwise coprime.  See note 54.

### Cubes

For `k=3`:

- mod 9 forces `a=0 mod 6`;
- mod 7 gives `H=3^b-1`, and cubes mod 7 are `{0,1,6}`; hence
  `b=0` or `2 mod 6`;
- if `b=0 mod 6`, then `7|H`, so `p=7`; the equation
  `7^{3m}=2^a+3^b-2` is a fixed-`S`-unit equation (`S={2,3,7}`),
  hence finite by Evertse;
- if `b=2 mod 6`, mod 13 gives `H=8`, so `a=0 mod 12` and
  `p=2,5,6 mod 13`;
- no cubes were found for `a,b<=5000` in the `b=2 mod 6` branch.

A stronger congruence reduction is in
`computations/cube_congruence_classes.py`.  Starting from
`a=0 mod12`, `b=2 mod6`, intersecting cube-residue conditions for
primes up to 5000 leaves exactly four classes:
\[
  a=0 \text{ or } 288 \pmod{1440},\qquad
  b=2 \text{ or } 272 \pmod{2160}.
\]
The key modulus is `q=433`, which kills 12 of the last 16 classes.
Thus any cube solution must lie in these four classes.  The cube
search in the `b=2 mod6` branch (a superset) found no solutions for
`a,b<=10000`.

### Three of the four classes are impossible

`computations/cube_class_killers.py` checks two further moduli:

- `q=271` kills both classes with `a=288`;
- `q=2161` kills `(a,b)=(0,272)`.

Thus only one class survives:
\[
  a\equiv0\pmod{1440},\qquad b\equiv2\pmod{2160}.
\]
A scan for a killer of this last class up to `q<=5*10^5` (with
extension periods below `2*10^6`) found none.  This is a strong
structural reduction; it is not yet a proof, because the last class
may still contain solutions.

### Why the last class cannot be killed modularly

The surviving class contains the point `(a,b)=(0,2)`:
\[
  2^0+3^2-2=8=2^3.
\]
If `a=0` is allowed in the family, this is a genuine (trivial) cube
solution.  More importantly, every congruence condition necessary for
a cube must allow this point, so **no set of residue conditions can
eliminate the class `(0,2)`**.  The modular approach is therefore
exhausted: it can reduce to one class, but not to zero.

For the actual family one usually takes `a>=2`, so `a=0` is excluded;
this exclusion is not visible to congruences.  A proof of no nontrivial
cube must use `a>0` (or `a>=2`) in a non-modular way, e.g. a
factorization/descent in the cubic form
\[
  p^3=A^3+9B^3-2,\qquad A=2^{a/3},\ B=3^{(b-2)/3}.
\]

### The case `b=2`

In the surviving class, `b=2160j+2`.  If `j=0`, then `b=2` and
`B=1`, so
\[
  p^3=A^3+7.
\]
But
\[
  (A+1)^3-A^3=3A^2+3A+1>7
\]
for `A>=2`, while `A^3<A^3+7<(A+1)^3`.  Hence `A^3+7` is not a cube.
Thus any nontrivial cube in the last class has `j>=1`, i.e. `b>=2162`.
Together with `a=1440i`, `i>=1`, this leaves only `i,j>=1`.
A direct integer-cube-root search for `1<=i,j<=10` finds no nontrivial
cube in this class.

### Size constraint

Write `p=A+k` with `k>=1`.  Then
\[
  9B^3-2=(A+k)^3-A^3=3A^2k+3Ak^2+k^3.
\]
If `A^2>=3B^3`, then
\[
  (A+1)^3-A^3=3A^2+3A+1>9B^3-2,
\]
so `A^3<A^3+9B^3-2<(A+1)^3`, impossible.  Hence every solution
satisfies
\[
  3A^2+3A+1\le 9B^3-2,
\]
in particular `A<sqrt(3) B^{3/2}`.  With `A=2^{480i}` and
`B=3^{720j}` this is the asymptotic restriction
\[
  \frac{i}{j}\lesssim
  \frac{2160\log 3}{960\log 2}\approx 3.56
  \qquad(j\ge1).
\]

### p-adic lift at 433 is trivial

For all four classes, `H=8 mod433`.  Since `x^3-8` has the simple root
`x=2` modulo 433 (`3*2^2=12` is invertible), Hensel's lemma lifts this
root to every power `433^m`.  Hence `H` is a cube in `Z_433` for every
element of the four classes; checking `H` modulo `433^2` or `433^3`
gives no extra obstruction.  The four-class reduction is therefore a
genuine mod-433 statement, not the first step of a p-adic contradiction.

### Higher prime exponents

For `q=5,7,11`, no solutions were found for small `a,b`.  For
`gcd(q,6)=1`, the map `x↦x^q` is an automorphism of `(Z/7)^*` and
`(Z/9)^*`, so the cube-style mod 7/9 obstruction disappears.  Taking
`l=1 mod q` gives a proper subgroup of `q`-th powers, but no single
modulus or pair of moduli (`l<=120`) eliminates all `(a,b)`.

## 3. Methods to try

1. **Fixed exponent, varying p.**  Use LTE and prime divisors of
   `2^a+3^b-2` to bound `k` or force `p` into a finite set.
2. **Fixed p.**  The equation is a fixed-`S`-unit problem; enumerate
   solutions for small `p` and look for a pattern.
3. **Modular covering.**  Combine cube-residue conditions modulo
   several primes to force `a,b` into a finite set of residue classes.
4. **Primitive divisors.**  Apply Zsigmondy-type results to
   `2^a+3^b-2`; the sequence is not a pure power, so this is delicate.
5. **Effective abc.**  A strong effective abc bound would bound `k`
   in terms of `p`; not available.

## 4. Deliverables

- A reproducible search for prime exponents `q<=11` and `a,b<=10^4`.
- A proof or disproof of the cube case (`k=3`).
- A structural classification of the `b=0 mod6` branch (finite).
- If no cube exists, extend to `q=5,7,11` by the same method.
