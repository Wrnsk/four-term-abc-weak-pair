"""Verify the H-on-I obstruction family of notes/17.

For primes H = 5 (mod 6), the tuple

    (H, -(H-1)/2, -(H-3)/2, -3, 1)

sums to zero, is pairwise coprime, has max |x_i| = H, has
z = x1+x2+x3 = 2, and every pair containing x1 has sum at least
(H+1)/2 in absolute value (for H > 7).

For tau < 1 the threshold

    T(H) = H / exp((log H)^tau * sqrt(log_2^*(H)))

satisfies T(H) -> infinity and T(H)/H -> 0, so for large H:
2 <= T(H) < H/2 < (H+1)/2.  Hence the pair (-3,1) is small, but no
pair containing the maximum is small: repartitioning with H on the
pair side is impossible for this family.
"""

from math import gcd, log, exp, sqrt

TAU = 0.5


def log_star2(H):
    return max(log(log(H)), 1.0)


def threshold(H, tau=TAU):
    return H / exp((log(H)) ** tau * sqrt(log_star2(H)))


def isprime(n):
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def main():
    print(f"tau = {TAU}")
    print(f"{'H':>4} {'T(H)':>10} {'2<=T':>5} {'min|H+xk|':>10} "
          f"{'(H+1)/2':>8} {'ok':>4}")
    for H in (p for p in range(5, 300) if isprime(p) and p % 6 == 5):
        xs = (H, -(H - 1) // 2, -(H - 3) // 2, -3, 1)
        assert sum(xs) == 0
        assert max(abs(x) for x in xs) == H
        assert all(gcd(abs(xs[i]), abs(xs[j])) == 1
                   for i in range(5) for j in range(i + 1, 5))
        z = xs[0] + xs[1] + xs[2]
        assert z == 2
        assert xs[3] + xs[4] == -2
        pairs_with_max = [abs(H + xs[k]) for k in range(1, 5)]
        t = threshold(H)
        ok = (2 <= t) and (min(pairs_with_max) > t)
        print(f"{H:>4} {t:>10.3f} {str(2 <= t):>5} "
              f"{min(pairs_with_max):>10} {(H + 1) // 2:>8} {str(ok):>4}")


if __name__ == "__main__":
    main()
