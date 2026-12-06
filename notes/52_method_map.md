# Method map: what could attack abc, abcd, and H1_2

This note records which known methods are relevant, and which are
structurally unable to give the missing quadratic radical estimate.

## 1. abc

Known approaches:

- Vojta's higher-dimensional conjectures and their consequences for
  abc/abcd (survey: R. Zhang, *The abcd conjecture, uniform
  boundedness, and dynamical systems*, arXiv:2206.09725);
- Inter-universal Teichmuller theory (claimed proof, not accepted as
  standard);
- effective abc / linear forms in logarithms;
- Frey curves and modularity (mostly for special signatures, not the
  general inequality);
- quantitative subspace and `S`-unit methods.

None of these gives H1_2.  abc itself is a **lower** bound on
`rad(H)rad(N)`; H1_2 is an **upper** bound on the ratio
`rad(N)/rad(H)`.  A proof of abc would not settle H1_2.

## 2. abcd

The relevant input is Pasten--Sepulveda-Manso,
*On the abc and the abcd conjectures*, arXiv:2406.05083.  Their
Theorem 2.2 (Matveev) gives a subexponential bound under a small
pair-sum hypothesis.  The project weakens that pair hypothesis for
`n=4` and reduces `n>=5` to H1_2.

This is the realistic niche: quantitative `abcd` under weakened pair
conditions, not abc itself.

## 3. Why standard tools do not give H1_2

- **Evertse / Evertse--Schlickewei--Schmidt.**  They bound the number
  of nondegenerate `S`-unit solutions for fixed `S`.  H1_2 needs a
  bound uniform in a growing `S`, and controls a radical ratio, not a
  solution count.  The known bounds are exponential in the rank; see
  the ESS survey literature.
- **Matveev.**  It gives lower bounds for linear forms in logarithms,
  hence upper bounds for solutions after absorption.  It does not give
  an upper bound for `rad(N)/rad(H)`.
- **Stewart--Tijdeman.**  Unconditional radical lower bounds are only
  logarithmic: `rad(abc) >> (log c)^{1/15}`.  H1_2 needs a polynomial
  bound, which is abc-type.
- **Squarefree sieve.**  For polynomials `f(n)`, abc implies the
  expected squarefree density (Granville; see also Murty--Pasten,
  *Counting squarefree values of polynomials with error term*).  For
  exponential sequences `2^a+3^b`, there is no polynomial sieve:
  the periods `ord_{p^2}` grow with `p`, and there is no averaging.
- **abc itself.**  Wrong direction: it allows `rad(H)` small and
  `rad(N)` large, which is exactly what H1_2 forbids.
- **CRT.**  Forcing `p^m | H` makes `H` exponentially larger than
  `p^m`; the forced divisor is too small relative to `H` (note 43 and
  note 48).
- **Modularity / Frey.**  Useful for excluding perfect-power
  signatures, not for bounding a radical ratio.

## 4. What would actually be needed

A proof of H1_2 would require one of:

1. a **uniform `S`-unit radical-ratio theorem**, polynomial in the
   rank, which is not known and would be a strong form of abc;
2. a **squarefree-values theorem for exponential sequences**
   `rad(2^a+3^b) >> rad(2^a+3^b-2)`, also not known;
3. an explicit construction of an infinite family with controlled
   powerful part, which is a squarefree-values problem in disguise.

A disproof would require an infinite family with unbounded
`Q = rad(N)/(36 rad(H))`; the CRT route does not control `rad(N)`.

## 5. Assessment

There is no known method that reaches H1_2.  The numerical evidence
suggests that H1_2 may be false, but its falsification is itself a
squarefree-values problem.  The honest status is:

- abc: out of reach;
- abcd: partial results under weakened pair conditions;
- H1_2: open, likely false, no known attack;
- the project's value is the reduction, the `n=4` weakening, the
  paper proof of `(W)`, and the formal conditional `n=5` theorem.
