# Squarefree values: a primer, and what it would do to URC

This note explains the squarefree-values problem and its exact relation
to URC/H1_2.  It is a primer, not a proof.

## 1. Definitions

- `n` is **squarefree** if no prime square divides it.
- `rad(n)` is the product of the distinct primes dividing `n`.
- `Z(n) = n/rad(n)` is the powerful part; `Z(n)=1` iff `n` is
  squarefree.

## 2. Squarefree values of polynomials

For a polynomial `f`, one asks whether `f(n)` is squarefree for
infinitely many `n`.  For linear `f` this is trivial; for
`f(n)=n²+1` it is already a sieve problem.  Known unconditional results
cover several classes (Estermann, Hooley, Greaves, Poonen and others);
the abc conjecture implies squarefree values for polynomials with no
fixed square divisor (Granville's survey:
<https://www.dms.umontreal.ca/~andrew/PDF/abc.pdf>).

For a general polynomial, the problem is open; the squarefree sieve
works because divisibility by `p²` is a condition on `n mod p²` and the
periods are polynomial in `p`.

## 3. Why exponential sequences are harder

For `N=2^a+3^b`, the condition `p² | N` is a condition on `(a,b)`
modulo `ord_{p²}(2)` and `ord_{p²}(3)`.  The periods grow like `p²`, the
conditions for different `p` are not independent, and there is no
polynomial sieve.  Squarefree values of `2^a+3^b` are therefore largely
open; standard polynomial squarefree theorems do not apply.

## 4. Relation to URC

Let `H=2^a+3^b-2`, `N=H+2`.  Then

```
Q = rad(N)/(36 rad(H)) = Z(H)/Z(N) · N/(36H).
```

- If `N` is squarefree (`Z(N)=1`) and `H` is powerful (`Z(H)` large),
  then `Q` is large.
- To refute URC it is enough to find infinitely many pairs with
  `Z(N)` bounded and `Z(H)→∞`.  Squarefree `N` is the extreme case.

## 5. The abc angle

abc for the triple `(H,2,N)` gives

```
2·rad(H)·rad(N) ≥ c·N^{1-ε}.
```

Combining with URC `rad(N) ≤ C rad(H)` yields

```
rad(H) ≥ c'·N^{(1-ε)/2}.
```

Thus **URC + abc** implies that `H=2^a+3^b-2` cannot be too powerful:
its radical must be almost `N^{1/2}`.  In particular, if one had an
infinite family with `rad(H)=N^{o(1)}`, abc would **refute** URC.

This is a conditional statement, not a proof.  It shows that URC is
in tension with abc on very powerful `H`, and explains why the CRT
construction `p^m | H` is the natural place to look for a
counterexample: one needs the other prime factors of `H` to stay
small, which is not controlled by the CRT.

## 6. What would count as progress

1. **Computational:** find CRT pairs with `Z(N)` small and `Z(H)` large,
   i.e. `Q` large.  A sequence with `Q→∞` refutes URC; a finite record
   only breaks a numerical bound.
2. **Theoretical:** prove `Z(N)` bounded on a CRT sequence (or prove
   `Z(N)` unbounded, which would support URC).
3. **abc-conditional:** prove that abc + a family with
   `rad(H)=N^{o(1)}` refutes URC; this is the cleanest conditional
   negative result available.

## 7. Status

- Linear H1/H1_0 are false (Evertse, note 42).
- URC/H1_2 are open; the record `Q≥4335.13` is finite.
- Squarefree values of `2^a+3^b` are open; the CRT construction does not
  control them (note 43).
- URC remains a research-level conjecture, likely false on random
  heuristics but unproved.
