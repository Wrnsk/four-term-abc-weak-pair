"""Targeted search over all a with S-smooth successor b=a+1.

Family A: H=2a+3, H-2=2a+1,

    R_bc/R = rad(2a+1) / (3 * rad(a) * rad(a+1)).

(The theorem radical is rad(bc); the factor rad(z)=2 is not included.)

Earlier searches required a itself to be S-smooth or a prime power.  This
script only requires b=a+1 to be S-smooth; the default set is
S={2,3,5,7,11,13,17,19,23,29,31} with N=10^15 (the S<=37 run used
N=10^14).  It covers a=19^3 (b=6860)
and the corrected family-A records:
a=13 287 035 238 784 (R_bc/R=8.678) and
a=84 397 424 534 527 (R_bc/R=29.145).  (The old R''/R values
17.356 and 58.289 included rad(z)=2.)

For each b:
  - b = 2 mod 3 (so H=2b+1 = 5 mod 6),
  - H=2b+1 prime,
  - a=b-1, factor a and 2b-1, compute the exact ratio.
"""

from math import gcd

PRIMES_S = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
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
    smooth = smooth_numbers(N)
    print(f"# {len(smooth)} smooth b up to {N}")
    hits = []
    for b in smooth:
        if b < 3 or b % 3 != 2:
            continue
        H = 2 * b + 1
        if not is_prime(H):
            continue
        a = b - 1
        r1 = rad_factor(2 * a + 1)
        ra = rad_factor(a)
        rb = rad_smooth(b)
        ratio = r1 / (3 * ra * rb)
        hits.append((ratio, a, r1, ra, rb, H))
    hits.sort(reverse=True)
    print(f"# hits: {len(hits)}")
    for ratio, a, r1, ra, rb, H in hits[:20]:
        print(f"  a={a:20d} H={H:20d} rad(2a+1)={r1:16d} "
              f"rad(a)={ra:10d} rad(a+1)={rb:6d} ratio={ratio:10.3f}")


if __name__ == "__main__":
    main()
