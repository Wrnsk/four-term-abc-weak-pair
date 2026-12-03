# H1 fails: a nonzero-small-pair family with growing ratio

## 1. The family

For `m ≥ 2` consider the `n=5` tuple

```
(1, 1, 2^m, -1, -(2^m+1)).
```

It sums to zero, is pairwise coprime, and has

```
H = 2^m+1,        small pair (1,1) with sum 2 ≠ 0.
```

So it lies in the **nonzero-small-pair** regime of note 29; `H` is off
the small pair.

## 2. The ratio

Take `a = H = 2^m+1`, `z = 2`.  The complement of the pair is
`{2^m, -1, -(2^m+1)}`, so

```
w = 2^m - 1,        a + z = 2^m + 3.
```

Hence

```
R  = rad(1·1·2^m·1·H) = rad(2^m)·rad(H) = 2·rad(H),
R_bc^+ = rad(H(H+2)) = rad(H)·rad(H+2)
```

(the last equality because `gcd(H,H+2)=gcd(H,2)=1`, `H` odd).  Therefore

```
R_bc^+/R = rad(H+2)/2 = rad(2^m+3)/2.                         (36.1)
```

## 3. Values

```
m=18: 2^18+3 = 262147 (prime),          ratio = 131073.5,
m=25: 2^25+3 = 33554435 = 5·6710887,    ratio = 16777217.5,
m=35: 2^35+3 = 34359738371 = 7·4908534053,
      ratio = 17179869185.5.
```

The ratio grows roughly like `2^{m-1}` when `2^m+3` has a large
radical; there are dips when it has repeated factors, but the computed
maximum keeps growing.

## 4. Consequence

- H1 with a uniform constant `C` is **false** for every
  `C < 17 179 869 185.5`; the data already refute any small constant.
- The sequence strongly suggests unboundedness; in any case it is not
  bounded by the project's other data.
- Even the weak form `R_bc^+ ≤ R^{1+ε}` fails along this family when
  `rad(H)` and `rad(H+2)` are both of size `H`: then
  `R_bc^+ ≈ H²` while `R ≈ 2H`.
- Therefore the conditional theorem of note 30 (nonzero small pair,
  H1) cannot be applied to close the case.  The nonzero-small-pair
  regime is **open**, and the constant/weak radical route is dead.

Together with note 35 (`H1_0` false), this leaves no viable radical
estimate for the `n≥5` cases.  The only remaining route is the
no-small-pair core / full abc-type input.

This is a negative result: it does not prove abc; it shows that the
radical reduction cannot prove the weakened `abcd` condition.
