"""Targeted search with a = p^k (small radical) and a+1 S-smooth.

Family A: H = 2a+3, H-2 = 2a+1,

    R''/R = 2 * rad(2a+1) / (3 * rad(a) * rad(a+1)).

The record H=13721 has a=6859=19^3 and a+1=6860=2^2*5*7^3, so rad(a)
is small but a is not S-smooth for S={2,...,17}.  This script searches
all prime powers a=p^k <= N with k >= 2, checks that a+1 is S-smooth
and H is prime, and computes the exact ratio.
"""

from math import gcd, isqrt

PRIMES_S = (2, 3, 5, 7, 11, 13, 17)
N = 10 ** 15
PMAX = 32_000_000  # covers p^2 <= 1e15

MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_sieve(n: int):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return is_p


def pollard(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        x, y, d = 2, 2, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor(n: int, out: set) -> None:
    if n == 1:
        return
    if is_prime(n):
        out.add(n)
        return
    d = pollard(n)
    factor(d, out)
    factor(n // d, out)


def rad_factor(n: int) -> int:
    fs: set = set()
    factor(n, fs)
    r = 1
    for p in fs:
        r *= p
    return r


def is_smooth(n: int) -> bool:
    for p in PRIMES_S:
        while n % p == 0:
            n //= p
    return n == 1


def rad_smooth(n: int) -> int:
    r = 1
    for p in PRIMES_S:
        if n % p == 0:
            r *= p
    return r


def main():
    is_p = prime_sieve(PMAX)
    powers = set()
    for p in range(2, PMAX + 1):
        if not is_p[p]:
            continue
        y = p * p
        while y <= N:
            powers.add(y)
            y *= p
    print(f"# prime powers up to {N}: {len(powers)}")
    hits = []
    for a in powers:
        if a % 3 != 1:
            continue
        b = a + 1
        if not is_smooth(b):
            continue
        H = 2 * a + 3
        if not is_prime(H):
            continue
        r1 = rad_factor(2 * a + 1)
        ra = rad_factor(a)
        rb = rad_smooth(b)
        ratio = 2 * r1 / (3 * ra * rb)
        hits.append((ratio, a, r1, ra, rb, H))
    hits.sort(reverse=True)
    print(f"# hits: {len(hits)}")
    for ratio, a, r1, ra, rb, H in hits[:20]:
        print(f"  a={a:20d} H={H:20d} rad(2a+1)={r1:16d} "
              f"rad(a)={ra:6d} rad(a+1)={rb:6d} ratio={ratio:10.3f}")


if __name__ == "__main__":
    main()
