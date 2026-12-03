"""Targeted search for large R_bc/R via smooth neighbours.

Family A (note 17 prime family, z=2), with a = (H-3)/2:

    H = 2a+3,   H-2 = 2a+1,
    R_bc/R = rad(2a+1) / (3 * rad(a) * rad(a+1)).

A sufficient condition for a large ratio is that a and a+1 have small
radical (S-smooth) and 2a+1 has a large prime factor; this script
targets that subcase.  It is not necessary: the record a=19^3 has
rad(a)=19 but is not 17-smooth.  The script:

1. generates S-smooth a up to N;
2. keeps family-A a (a >= 2, a = 1 mod 3) such that a+1 is S-smooth
   and H=2a+3 is prime;
3. factors 2a+1 (Pollard rho) and computes the exact ratio.

This is a targeted S-unit search, not a complete scan.
"""

from math import gcd

PRIMES = (2, 3, 5, 7, 11, 13, 17)
N = 10 ** 15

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
    for p in PRIMES:
        while n % p == 0:
            n //= p
    return n == 1


def rad_smooth(n: int) -> int:
    r = 1
    for p in PRIMES:
        if n % p == 0:
            r *= p
    return r


def smooth_numbers(limit: int):
    out = [1]
    for p in PRIMES:
        new = []
        for x in out:
            y = x
            while y <= limit:
                new.append(y)
                y *= p
        out = new
    return out


def main():
    smooth = smooth_numbers(N)
    print(f"# {len(smooth)} smooth numbers up to {N}")
    pairs = []
    for a in smooth:
        if a < 2 or a % 3 != 1:
            continue
        if not is_smooth(a + 1):
            continue
        if not is_prime(2 * a + 3):
            continue
        pairs.append(a)
    print(f"# smooth pairs with H prime: {len(pairs)}")
    hits = []
    for a in pairs:
        p1 = 2 * a + 1
        r1 = rad_factor(p1)
        ra = rad_smooth(a)
        rb = rad_smooth(a + 1)
        ratio = r1 / (3 * ra * rb)
        hits.append((ratio, a, r1, ra, rb, p1))
    hits.sort(reverse=True)
    for ratio, a, r1, ra, rb, p1 in hits[:20]:
        print(f"  a={a:20d} H={2*a+3:20d} "
              f"rad(2a+1)={r1:16d} rad(a)={ra:8d} rad(a+1)={rb:8d} "
              f"ratio={ratio:12.3f}")


if __name__ == "__main__":
    main()
