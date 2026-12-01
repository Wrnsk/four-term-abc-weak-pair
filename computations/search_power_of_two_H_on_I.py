"""Search for R < H obstructions with H = 2^k (restricted smooth search).

Pattern:
    (H, -B, -(A-z), C, -(z+C)),
with H = 2^k, A + B = H, z even, 0 < z <= T(H), and C a small odd
integer.  Then the sum is zero, the triple sum is z, the small pair is
(C, -(z+C)) with sum -z, and the pairs containing H are

    A, B+z, H+C, H-z-C.

The obstruction condition is

    z <= T(H) < min(A, B+z).

We restrict A, B, A-z to {3,5,7,11,13,17}-smooth numbers and C to
small odd values; this is the regime where R < H is possible.  This is
a restricted search, not a proof.
"""

from math import gcd, log, exp, sqrt

TAU = 0.5
PRIMES = (3, 5, 7, 11, 13, 17)
KMAX = 30
ZMAX = 20
CS = (-5, -3, -1, 1, 3, 5)


def log_star2(H):
    return max(log(log(H)), 1.0)


def threshold(H):
    return H / exp((log(H)) ** TAU * sqrt(log_star2(H)))


def smooth_numbers(limit, primes=PRIMES):
    out = [1]
    for p in primes:
        new = []
        for x in out:
            y = x
            while y <= limit:
                new.append(y)
                y *= p
        out = new
    return sorted(set(out))


def is_smooth(n, primes=PRIMES):
    if n <= 0:
        return False
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def radical_small(n):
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
    limit = 1 << KMAX
    smooth = smooth_numbers(limit)
    print(f"# smooth numbers up to 2^{KMAX}: {len(smooth)}")
    hits = 0
    for k in range(5, KMAX + 1):
        H = 1 << k
        T = threshold(H)
        zmax = min(ZMAX, int(T))
        for z in range(2, zmax + 1, 2):
            for A in smooth:
                if not (T < A < H):
                    continue
                B = H - A
                if B <= 0 or B + z <= T:
                    continue
                if not (is_smooth(B) and is_smooth(A - z)):
                    continue
                for C in CS:
                    if z + C == 0:
                        continue
                    terms = (-B, -(A - z), C, -(z + C))
                    ok = True
                    for i in range(4):
                        for j in range(i + 1, 4):
                            if gcd(abs(terms[i]), abs(terms[j])) != 1:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    # terms are odd (H is a power of two)
                    if any(t % 2 == 0 for t in terms):
                        continue
                    R = 2 * radical_small(B) * radical_small(A - z) \
                        * radical_small(C) * radical_small(z + C)
                    if R >= H:
                        continue
                    xs = (H, -B, -(A - z), C, -(z + C))
                    print(f"k={k} H={H} z={z} T={T:.3f} A={A} B={B} "
                          f"C={C} R={R} xs={xs} "
                          f"pairs_max={[A, B + z, H + C, H - z - C]}")
                    hits += 1
    print(f"# hits: {hits}")


if __name__ == "__main__":
    main()
