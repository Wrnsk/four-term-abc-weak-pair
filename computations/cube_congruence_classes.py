"""Reduce the cube equation 2^a+3^b-2=p^3 to congruence classes.

The script starts from the necessary conditions
  a = 0 mod 12,  b = 2 mod 6
(mod 9/13 and mod 7), then intersects cube-residue conditions for
compatible primes (orders dividing the current periods).  Up to
prime 5000 the classes reduce to four:

  a = 0 or 288 mod 1440,  b = 2 or 272 mod 2160.

The key modulus is 433.
"""

from math import gcd, lcm

BASE = [(a, b) for a in range(12) if a % 12 == 0
        for b in range(6) if b % 6 == 2]
P2_BASE, P3_BASE = 12, 6


def divisors(n: int):
    out = []
    for d in range(1, int(n ** 0.5) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def order(base: int, q: int):
    if gcd(base, q) != 1:
        return None
    for d in divisors(q - 1):
        if pow(base, d, q) == 1:
            return d
    return None


def primes_upto(n: int):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def main():
    classes = list(BASE)
    P2, P3 = P2_BASE, P3_BASE
    for q in primes_upto(5000):
        if q in (2, 3):
            continue
        o2, o3 = order(2, q), order(3, q)
        if o2 is None or o3 is None:
            continue
        nP2, nP3 = lcm(P2, o2), lcm(P3, o3)
        if nP2 * nP3 > 5_000_000:
            continue
        cubes = {pow(x, 3, q) for x in range(q)}
        expanded = {
            (a + i * P2, b + j * P3)
            for a, b in classes
            for i in range(nP2 // P2)
            for j in range(nP3 // P3)
        }
        new = [
            (a, b) for a, b in expanded
            if (pow(2, a, q) + pow(3, b, q) - 2) % q in cubes
        ]
        if len(new) < len(classes):
            print(f"q={q}: {len(classes)} -> {len(new)} {new}")
        classes, P2, P3 = new, nP2, nP3
        if not classes:
            print("EMPTY")
            return
    print("periods", P2, P3)
    print("remaining classes:", classes)


if __name__ == "__main__":
    main()
