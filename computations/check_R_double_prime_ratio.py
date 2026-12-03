"""Check the ratio R_bc/R for the small-singleton reduction of note 19.

Theorem 2.2 uses rad(bc), not rad(abc).  For the H-on-I families of
notes 17/18, the natural three-term reduction uses the small term z
and the triple (z, x_1, -(x_1+z)).  The theorem radical is:

    family A (z=2):   R_bc = rad(H*(H-2)),
    family B (z=-1):  R_bc = rad(H*(H-1)),

(the file name is historical; the old R'' included rad(z)).

with R = rad(x_1 x_2 x_3 x_4 x_5) in both cases.

If R_bc/R is unbounded, the reduction cannot give log H << R^eps.
If it stays bounded (or subpolynomial), the route may be repairable.

Families checked:
  A. note 17 prime family: H prime = 5 mod 6,
     x = (H, -(H-1)/2, -(H-3)/2, -3, 1), z = 2.
  B. note 18 family: H = 5 mod 12,
     x = (H, -(H+1)/2, -(H-3)/2, -1, -1, 1), z = -1.
"""

from math import gcd, log

N = 200000


def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return is_p


def rad(n):
    n = abs(n)
    r = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            r *= d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        r *= n
    return r


def main():
    is_p = sieve(N)

    print("Family A: H prime = 5 mod 6, z = 2")
    best = []
    for H in range(11, N + 1):
        if H % 6 != 5 or not is_p[H]:
            continue
        R = rad(H) * rad((H - 1) // 2) * rad((H - 3) // 2) * 3
        R2 = rad(H * (H - 2))
        ratio = R2 / R
        best.append((ratio, H, R, R2))
    best.sort(reverse=True)
    for ratio, H, R, R2 in best[:10]:
        print(f"  H={H:6d} R={R:10d} R_bc={R2:10d} "
              f"ratio={ratio:8.3f} logH={log(H):6.3f} "
              f"logratio/logH={log(ratio)/log(H):7.4f}")
    print(f"  count={len(best)}, max ratio={best[0][0]:.3f} at H={best[0][1]}")

    print("Family B: H = 5 mod 12, z = -1")
    best = []
    for H in range(5, N + 1):
        if H % 12 != 5:
            continue
        R = rad(H) * rad((H + 1) // 2) * rad((H - 3) // 2)
        R2 = rad(H * (H - 1))  # z=-1, x1+z = H-1
        ratio = R2 / R
        best.append((ratio, H, R, R2))
    best.sort(reverse=True)
    for ratio, H, R, R2 in best[:10]:
        print(f"  H={H:6d} R={R:10d} R_bc={R2:10d} "
              f"ratio={ratio:8.3f} logH={log(H):6.3f} "
              f"logratio/logH={log(ratio)/log(H):7.4f}")
    print(f"  count={len(best)}, max ratio={best[0][0]:.3f} at H={best[0][1]}")


if __name__ == "__main__":
    main()
