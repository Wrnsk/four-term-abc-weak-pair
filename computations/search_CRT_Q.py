"""CRT construction: force p^m | H = 2^a+3^b-2 with balanced a,b.

For a multiple of ord_{p^m}(2) and b multiple of ord_{p^m}(3),
H is divisible by p^m.  We choose small multipliers u,v to keep
2^a and 3^b comparable, then compute a rigorous lower bound for

    Q = rad(H+2) / (36 rad(H))

using only the small prime divisors found by trial division.
"""

from math import gcd, log

PRIMES = [5, 7, 11, 13]
SMALL_LIMIT = 50000


def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(n + 1) if is_p[i]]


SMALL = sieve(SMALL_LIMIT)


def order(a, n):
    x = 1
    for k in range(1, n + 1):
        x = x * a % n
        if x == 1:
            return k
    raise ValueError("order not found")


def logbig(n):
    s = str(n)
    if len(s) <= 300:
        return log(n)
    return log(int(s[:30])) + (len(s) - 30) * log(10)


def off_pair(H, minpair, tau=0.5):
    lh = logbig(H)
    return logbig(minpair) > lh - lh ** tau


def valuations(n):
    """Return (product p^{e-1}, product of distinct small primes)."""
    z = 1
    rad = 1
    for p in SMALL:
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            z *= p ** (e - 1)
            rad *= p
    return z, rad


def main():
    rows = []
    for p in PRIMES:
        for m in range(2, 6):
            mod = p ** m
            o2, o3 = order(2, mod), order(3, mod)
            best = None
            for u in range(1, 21):
                for v in range(1, 21):
                    a, b = u * o2, v * o3
                    if a > 5000 or b > 5000:
                        continue
                    err = abs(a * log(2) - b * log(3))
                    if best is None or err < best[0]:
                        best = (err, a, b)
            if best is None:
                continue
            _, a, b = best
            H = 2 ** a + 3 ** b - 2
            if H % mod != 0:
                continue
            A, B = 2 ** a, 3 ** b
            minpair = min(B - 2, A - 2, H + 1)
            if not off_pair(H, minpair):
                continue
            zH, radH_small = valuations(H)
            zN, radN_small = valuations(H + 2)
            # Q = rad(N)/(36 rad(H)); lower bound from known factors only.
            Qlow = radN_small * zH / (36 * H)
            rows.append((Qlow, p, m, a, b, H, minpair, zH, radN_small))
    rows.sort(reverse=True)
    print("# Qlow p m a b H_digits minpair zH radN_small")
    for row in rows[:20]:
        Qlow, p, m, a, b, H, minpair, zH, radN_small = row
        print(Qlow, p, m, a, b, len(str(H)), minpair, zH, radN_small)


if __name__ == "__main__":
    main()
