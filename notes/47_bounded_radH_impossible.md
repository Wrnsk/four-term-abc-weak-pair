# Bounded rad(H) is impossible for an infinite family

This note closes a possible misunderstanding in the abc-conditional
attack on URC.

## 1. Statement

There is no infinite family of pairs `(a,b)` with

```
H = 2^a + 3^b - 2,        rad(H) ≤ B
```

for a fixed `B`.

**Proof.**  If `rad(H) ≤ B`, all prime divisors of `H` lie in the fixed
finite set `S={p : p≤B}∪{2,3}`.  The equation

```
2^a + 3^b - H = 2
```

is an `S`-unit equation in three terms.  For fixed `S`, Evertse's
finiteness theorem for the multi-term `S`-unit equation gives only
finitely many solutions.  Hence `rad(H)` cannot be bounded along an
infinite family.  ∎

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

The only way to contradict URC through the radical of `H` is an
infinite family with

```
rad(H) = N^{o(1)}     (S growing with N),
```

not bounded `rad(H)`.  The CRT construction `p^m | H` controls one
prime power, but not the other prime factors of `H`; it does not give
`rad(H)=N^{o(1)}`.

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
