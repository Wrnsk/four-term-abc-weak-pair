"""Targeted search for family B (note 18, z=-1).

With a=(H-3)/2, H=2a+3,

    R_bc/R = rad(2(a+1)) / (rad(a) * rad(a+2)).

Large ratios require a and a+2 to be S-smooth (small denominators) and
a+1 to have a large radical.  The old maximum 5.196 at H=140453 has
a=5^2*53^2, a+2=3^5*17^2, rad(2(a+1))=2*35113
(35113=13*37*73 is composite but squarefree).  The search below finds
a=7,263,025=5^2*7^4*11^2, a+2=3^11*41, H=14,526,053 prime,
R_bc/R=153.374.  Note 18's family is defined for all H≡5 mod12, so no
primality filter is applied; the second value is 19.694 at
a=9,447,152,317 (composite H).

The smooth numbers are generated as a stream (no large list), so N can
be increased without huge memory.  With S<=47 and N=10^13 there are
140 hits and the maximum is still 153.374.
"""

from math import gcd

PRIMES_S = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
N = 10 ** 13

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


def smooth_stream(limit: int, idx: int = 0, current: int = 1):
    """Yield all PRIMES_S-smooth numbers <= limit without storing them."""
    if idx == len(PRIMES_S):
        yield current
        return
    p = PRIMES_S[idx]
    y = current
    while y <= limit:
        yield from smooth_stream(limit, idx + 1, y)
        y *= p


def main():
    print(f"# streaming S-smooth a up to {N}")
    hits = []
    for a in smooth_stream(N):
        if a < 2 or a % 6 != 1:
            # note 18 subfamily H ≡ 5 mod 12 (a ≡ 1 mod 6);
            # a ≡ 5 mod 6 is a different valid family and is not searched
            continue
        b = a + 2
        if not is_smooth(b):
            continue
        H = 2 * a + 3
        # note 18 family is defined for every H = 5 mod 12;
        # primality of H is not required.
        r1 = rad_factor(2 * (a + 1))
        ra = rad_smooth(a)
        rb = rad_smooth(b)
        ratio = r1 / (ra * rb)
        hits.append((ratio, a, r1, ra, rb, H))
    hits.sort(reverse=True)
    print(f"# hits: {len(hits)}")
    for ratio, a, r1, ra, rb, H in hits[:20]:
        print(f"  a={a:16d} H={H:16d} rad(2a+2)={r1:16d} "
              f"rad(a)={ra:8d} rad(a+2)={rb:8d} ratio={ratio:10.3f}")


if __name__ == "__main__":
    main()
