# S-unit CRT construction: why it does not give H1_2

This note records an attempted falsification of H1_2 via a CRT
construction of powerful values `H = 2^a+3^b-2`.

## 1. The construction

Fix a prime `p ∤ 6` and `m ≥ 2`.  If

```
a ≡ 0 (mod ord_{p^m}(2)),      b ≡ 0 (mod ord_{p^m}(3)),
```

then `2^a ≡ 3^b ≡ 1 (mod p^m)`, hence

```
p^m | 2^a + 3^b - 2 = H.
```

Choosing small multipliers `u,v` with
`a = u·ord_{p^m}(2)`, `b = v·ord_{p^m}(3)` keeps `2^a` and `3^b`
comparable, so `H` is off every small pair.  This gives

```
Z(H) = H/rad(H) ≥ p^{m-1}.
```

For fixed `p` and `m`, the construction is unconditional.

## 2. What Q needs

For the H1 family,

```
Q = rad(H+2)/(36 rad(H)) = Z(H)·rad(H+2)/(36 H).
```

The CRT construction controls `Z(H)` from below (a power of `p`), but
it gives **no lower bound** for `rad(H+2)`.  Using only the small prime
divisors of `H+2` found by trial division gives the crude bound

```
Q ≥ (product of known primes of H+2)·Z(H)/(36H),
```

which is tiny for the constructed 100–1200 digit values (the script
`computations/search_CRT_Q.py` returns values like `10^{-32}` and
`0`; no record).

## 3. The missing theorem

To turn the CRT construction into unbounded `Q`, one would need

```
rad(2^a+3^b)  large  (close to N)
```

along the CRT sequence `a = u·ord_{p^m}(2)`, `b = v·ord_{p^m}(3)`.
Equivalently, one needs a **squarefree-values lower bound** for
`2^a+3^b` on this exponential-congruence sequence.  No such theorem is
known; this is the same uniform radical-ratio wall as note 40, not a
standard `S`-unit statement.

## 4. Conclusion

- Evertse's `S`-unit theorem proves the **linear** H1/H1_0 false
  (note 42).
- A CRT construction proves `p^m | H` for every `m`, but does not
  control `rad(H+2)`; the computed lower bounds for `Q` are negligible.
- To refute H1_2 one needs unbounded `Q`, i.e. large `rad(H+2)` on the
  CRT sequence; this is a squarefree-values problem, not a fixed-`S`
  finiteness statement.
- Going deeper into S-unit theory explains the obstruction but does
  not by itself prove or refute H1_2.

The script is `computations/search_CRT_Q.py`; it is a negative
experiment, not evidence for H1_2.
