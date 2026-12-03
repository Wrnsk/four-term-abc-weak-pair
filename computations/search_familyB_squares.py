"""Family B with a = x^2 (square pattern).

For a=x^2, H=2x^2+3,

    R''/R = rad(2(x^2+1)) / (rad(x) * rad(x^2+2)).

The known records are squares:
  x=265  -> a=70225,   a+2=70227=3^5*17^2,   ratio 5.196;
  x=2695 -> a=7263025, a+2=7263027=3^11*41,  ratio 153.374.

This script searches S-smooth x with S-smooth x^2+2, H prime, and
factors x^2+1 to compute the exact ratio.
"""

from math import gcd

PRIMES_S = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
            53, 59, 61)
XMAX = 10 ** 8  # 445,081 smooth x; 10 hits, max at x=2695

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


def smooth_numbers(limit: int):
    out = [1]
    for p in PRIMES_S:
        new = []
        for x in out:
            y = x
            while y <= limit:
                new.append(y)
                y *= p
        out = new
    return out


def main():
    smooth = smooth_numbers(XMAX)
    print(f"# {len(smooth)} smooth x up to {XMAX}")
    hits = []
    for x in smooth:
        if x < 2:
            continue
        y = x * x + 2
        if not is_smooth(y):
            continue
        H = 2 * x * x + 3
        if not is_prime(H):
            continue
        r1 = rad_factor(2 * (x * x + 1))
        rx = rad_smooth(x)
        ry = rad_smooth(y)
        ratio = r1 / (rx * ry)
        hits.append((ratio, x, r1, rx, ry, H))
    hits.sort(reverse=True)
    print(f"# hits: {len(hits)}")
    for ratio, x, r1, rx, ry, H in hits[:20]:
        print(f"  x={x:12d} a={x*x:16d} H={H:16d} "
              f"rad(2x^2+2)={r1:16d} rad(x)={rx:8d} "
              f"rad(x^2+2)={ry:8d} ratio={ratio:10.3f}")


if __name__ == "__main__":
    main()
