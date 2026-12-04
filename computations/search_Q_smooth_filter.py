"""Targeted Q>793 search: only very smooth H can beat the record.

For H1,  Q = rad(H+2) / (36 rad(H)).
For H1_0,Q = rad(H+1) / (36 rad(H)).
Since rad(H+2) <= H+2, a necessary condition for Q>793 is
rad(H) < (H+2)/(36*793) ~ H/28548.  We trial-divide H by primes
<= 1e6 and skip unless the remaining cofactor is below that threshold.
"""

from math import gcd, log

from search_H1_2_exponent import factor, rad, T

LIMIT = 10 ** 6


def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(n + 1) if is_p[i]]


PRIMES = sieve(LIMIT)
TARGET = 793.0


def partial_rad(n):
    r = 1
    for p in PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
    return r, n


def main():
    rows = []
    for a in range(2, 61):
        for b in range(1, 61):
            A, B = 2 ** a, 3 ** b
            for kind in ("H1", "H1_0"):
                H = A + B - 2 if kind == "H1" else A + B
                if gcd(H, A) != 1 or gcd(H, B) != 1 or gcd(A, B) != 1:
                    continue
                if kind == "H1":
                    minpair = min(B - 2, A - 2, H + 1)
                    S = A + B
                else:
                    minpair = min(B, A, H + 1, A - 1, B - 1, abs(A - B))
                    S = A + B + 1
                if minpair <= T(H):
                    continue
                rH_small, cof = partial_rad(H)
                # rad(H) >= rH_small * cof, but cof may have factors.
                # Necessary condition for Q>TARGET:
                # rad(H) < S/(36*TARGET).
                if cof > S / (36.0 * TARGET):
                    continue
                rH, rS = rad(H), rad(S)
                R, Rbc = 6 * rH, rH * rS
                Q = Rbc / (R * R)
                rows.append((Q, kind, a, b, H, minpair, R, Rbc, rH, rS))
    rows.sort(reverse=True)
    print("# Q family a b H minpair R Rbc radH radS")
    for row in rows[:25]:
        print(" ".join(str(x) for x in row))


if __name__ == "__main__":
    main()
