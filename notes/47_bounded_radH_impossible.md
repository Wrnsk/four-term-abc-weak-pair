# Bounded rad(H) is impossible for an infinite family with a≥2

This note closes a possible misunderstanding in the abc-conditional
attack on URC.

## 1. Statement

For `a ≥ 2`, there is no infinite family of pairs `(a,b)` with

```
H = 2^a + 3^b - 2,        rad(H) ≤ B
```

for a fixed `B`.

The condition `a ≥ 2` is necessary: for `a=1`, `H=3^b` and
`rad(H)=3` for every `b`.  That is a degenerate family (the pair
`(H,-3^b)` sums to zero), not a valid H1_2 tuple.

**Proof for `a≥2`.**  If `rad(H) ≤ B`, all prime divisors of `H` lie in
the fixed finite set `S={p : p≤B}∪{2,3}`.  After dividing

```
2^a + 3^b - H = 2
```

by `2`, the three terms are `S`-units.  For `a≥2` no proper subsum
vanishes: `2^{a-1}+3^b/2>0`; `2^{a-1}-H/2=0` would give `H=2^a` and
`3^b=2`, impossible; `3^b/2-H/2=0` would give `H=3^b` and `2^a=2`,
i.e. `a=1`.  Hence the solution is non-degenerate, and Evertse's
finiteness theorem for the multi-term `S`-unit equation gives only
finitely many solutions.  ∎

## 2. Consequence for the abc-conditional route

Note 46 proved:

```
abc + URC  ⇒  rad(H) ≥ c·N^{1/2-ε},
```

and unconditionally

```
URC + Stewart–Tijdeman  ⇒  rad(H) ≥ c·(log N)^{1/30}.
```

A bounded-`rad(H)` infinite family would refute URC, but §1 shows that
such a family **does not exist**.  So this particular disproof route is
vacuous: it cannot be used.

## 3. What remains

The strongest sufficient condition is an infinite family with

```
rad(H) ≤ N^{1/2-δ}        (δ>0),
```

not bounded `rad(H)`.  The case `rad(H)=N^{o(1)}` is an extreme
sub-case.  The CRT construction `p^m | H` controls one prime power, but
not the other prime factors of `H`; it does not give the threshold.

Alternatively, one can attack URC from the `N` side: an infinite family
with `Z(N)` bounded (squarefree or nearly) and `Z(H)→∞` would refute
URC (note 44).

## 4. Status

- Bounded `rad(H)` infinite family: impossible (Evertse).
- `rad(H)=N^{o(1)}` family: unknown; would refute URC under abc.
- Squarefree-values on the CRT sequence: open; would refute URC
  unconditionally if it gives `Z(N)` bounded.
- URC remains open; the abc-conditional theorem of note 46 does not
  refute it by itself.
