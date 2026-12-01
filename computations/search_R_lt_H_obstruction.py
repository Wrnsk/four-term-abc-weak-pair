"""Search for H-on-I repartitioning obstructions in the nontrivial regime R < H.

If R >= H, the desired conclusion log H << R^eps is easy (R is already
large).  The hard regime is R < H.  This script looks for quintuples with
H on I, a small triple sum z, R < H, and no small pair containing H.

It finds, for example, H = 32:
    (32, -27, -1, -5, 1),  z = 4,  R = 30,  T(32) ~ 4.016,
    pairs with H: 5, 31, 27, 33.

So the repartitioning no-go is not confined to the trivial R >= H regime.
"""

from math import gcd, log, exp, sqrt
from itertools import combinations

N = 40
TAU = 0.5


def log_star2(H):
    return max(log(log(H)), 1.0)


def threshold(H, tau=TAU):
    return H / exp((log(H)) ** tau * sqrt(log_star2(H)))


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
    hits = []
    for H in range(2, N + 1):
        thr = threshold(H)
        for x2 in range(-N, N + 1):
            if x2 == 0:
                continue
            for x3 in range(-N, N + 1):
                if x3 == 0:
                    continue
                for x4 in range(-N, N + 1):
                    if x4 == 0:
                        continue
                    x5 = -(H + x2 + x3 + x4)
                    if x5 == 0 or abs(x5) > N:
                        continue
                    xs = (H, x2, x3, x4, x5)
                    if max(abs(x) for x in xs) != H:
                        continue
                    if any(gcd(abs(xs[i]), abs(xs[j])) != 1
                           for i, j in combinations(range(5), 2)):
                        continue
                    z = H + x2 + x3
                    if z == 0 or abs(z) > thr:
                        continue
                    R = 1
                    for x in xs:
                        R = rad(R * rad(x))
                    if R >= H:
                        continue
                    if any(abs(H + xs[k]) <= thr for k in range(1, 5)):
                        continue
                    hits.append((xs, z, R, thr))
    print(f"N={N}, tau={TAU}: R<H obstructions: {len(hits)}")
    for xs, z, R, thr in hits[:20]:
        print("  x =", xs, " z =", z, " R =", R,
              " T =", round(thr, 4),
              " pairs with H =", [abs(xs[0] + xs[k]) for k in range(1, 5)])


if __name__ == "__main__":
    main()
