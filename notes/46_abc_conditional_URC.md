# abc versus URC: a conditional theorem

This note proves a clean conditional statement relating abc and URC.

## 1. abc

For every `ε>0` there is `c_ε>0` such that for pairwise coprime
positive integers `x+y=z`,

```
rad(x y z) ≥ c_ε · z^{1-ε}.
```

## 2. The theorem

Let `N=2^a+3^b`, `H=N-2`.  Assume abc.  Then URC
(`rad(N) ≤ C rad(H)`) implies

```
rad(H) ≥ c' · N^{(1-ε)/2}                                   (46.1)
```

for every `ε>0`, with `c'=c' (C,ε)`.

**Proof.**  Apply abc to the coprime triple `H+2=N`, i.e.
`x=H`, `y=2`, `z=N`.  Since `H` is odd and `gcd(H,N)=1`,

```
rad(2 H N) = 2·rad(H)·rad(N) ≥ c_ε · N^{1-ε}.
```

Under URC, `rad(N) ≤ C rad(H)`.  Hence

```
2C·rad(H)^2 ≥ c_ε·N^{1-ε},
```

which gives (46.1).  ∎

## 3. Corollary: a conditional disproof of URC

Suppose there is an infinite family of pairs `(a,b)` with

```
rad(2^a+3^b-2) = (2^a+3^b-2)^{o(1)}.
```

Then abc **plus the existence of this family** implies that URC_valid
is false.

Indeed, (46.1) says `rad(H) ≥ c' N^{1/2-ε}` for every `ε>0`, while the
family has `rad(H)=N^{o(1)}`; for large members and `ε<1/2` this is a
contradiction.

Equivalently: **URC + abc forbid an infinite family of very powerful
`H=2^a+3^b-2`.**

More generally, (46.1) shows that abc + URC refute any infinite family
with

```
rad(H) ≤ N^{1/2-δ}        (δ>0).
```

For example, a family with a fourth-power divisor `p^4 | H` and
`p ≥ H^{1/4}` has `rad(H) ≤ H/p^3 ≤ H^{1/4}`, which is in the
refuting range.  A cube divisor `p^3|H` with `p≥H^{1/4}` gives only
`rad(H)≤H^{1/2}`, not `H^{1/2-δ}`, so it is insufficient.  Both are
weaker than `rad(H)=N^{o(1)}` but still not known.

## 3b. An unconditional weak consequence

Stewart–Tijdeman (unconditional) gives, for coprime `x+y=z`,

```
rad(x y z) ≥ c · (log z)^{1/15}
```

(equivalently `z < exp(K·rad(xyz)^15)`; see the
[abc survey](https://en.wikipedia.org/wiki/Abc_conjecture)).  Applying
this to
`(H,2,N)` and using URC,

```
2C·rad(H)^2 ≥ c·(log N)^{1/15},
```

so

```
rad(H) ≥ c' · (log N)^{1/30}.                                (46.2)
```

This is unconditional (given URC): URC implies that `rad(H)` cannot be
bounded along an infinite family; it must grow at least logarithmically.
In particular, an infinite family with **bounded** `rad(H)` would
refute URC unconditionally.  We do not know such a family; the CRT
construction only bounds one prime power, not the whole radical.

## 4. What this does and does not give

- It is a **conditional** disproof of URC: it assumes abc and an
  infinite family with `rad(H)=N^{o(1)}`.
- It does **not** produce such a family.  The CRT construction
  `p^m | H` (note 43) controls one prime power but not the other prime
  factors of `H`; it does not give `rad(H)=N^{o(1)}`.
- It shows the precise tension: URC is an anti-powerful statement,
  while abc (for `(H,2,N)`) forces `rad(H)` to be large when `N` grows.
- Without abc, the theorem is unconditional in the implication
  `URC ⇒ rad(H) ≥ c'N^{1/2-ε}` only if one has abc; no unconditional
  lower bound of this strength is known.

## 5. Status

- Linear H1/H1_0 are false (Evertse, note 42).
- URC/H1_2 are open; the record is `Q≥4335.13` (note 42).
- abc + an infinite very-powerful-`H` family would refute URC.
- Unconditionally, URC + Stewart–Tijdeman already gives
  `rad(H) ≥ c(log N)^{1/30}`; a bounded-`rad(H)` infinite family would
  refute URC unconditionally.
- No such family is known; the CRT route does not supply it.

This is a conditional result, not a proof or disproof of URC.
