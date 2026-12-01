"""Verify the infinite |J|>=3 family of notes/18.

For H = 5 (mod 12), H >= 5, the tuple

    (H, -(H+1)/2, -(H-3)/2, -1, -1, 1)

sums to zero, is pairwise coprime, has max |x_i| = H, has
z = x4+x5+x6 = -1, and every pair containing H has sum at least
(H-1)/2.  For tau < 1 and H large, 1 <= T(H) < H/e < (H-1)/2, so
no |J|=2 repartitioning works.

This script checks the algebraic conditions and the inequality
1 <= T(H) < min pair for tau = 1/2.
"""

from math import gcd, log, exp, sqrt

TAU = 0.5


def log_star2(H):
    return max(log(log(H)), 1.0)


def threshold(H, tau=TAU):
    return H / exp((log(H)) ** tau * sqrt(log_star2(H)))


def main():
    print(f"tau = {TAU}")
    print(f"{'H':>4} {'T(H)':>10} {'min|H+xk|':>10} {'z':>3} {'ok':>4}")
    for H in range(5, 301):
        if H % 12 != 5:
            continue
        xs = (H, -(H + 1) // 2, -(H - 3) // 2, -1, -1, 1)
        assert sum(xs) == 0
        assert max(abs(x) for x in xs) == H
        assert all(gcd(abs(xs[i]), abs(xs[j])) == 1
                   for i in range(6) for j in range(i + 1, 6))
        z = xs[3] + xs[4] + xs[5]
        assert z == -1
        pairs_with_max = [abs(H + xs[k]) for k in range(1, 6)]
        t = threshold(H)
        ok = (1 <= t) and (min(pairs_with_max) > t)
        print(f"{H:>4} {t:>10.3f} {min(pairs_with_max):>10} {z:>3} "
              f"{str(ok):>4}")


if __name__ == "__main__":
    main()
