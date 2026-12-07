"""Kill three of the four cube congruence classes.

The four classes from `cube_congruence_classes.py` are

  (0,2), (0,272), (288,2), (288,272)

for (a mod 1440, b mod 2160).  The modulus 271 kills the two classes
with a=288, and 2161 kills (0,272).  Only (0,2) survives.
"""

from math import gcd, lcm

P2, P3 = 1440, 2160
CLASSES = [(0, 2), (0, 272), (288, 2), (288, 272)]
Q1, Q2 = 271, 2161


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


def survives(q: int, a0: int, b0: int) -> bool:
    o2, o3 = order(2, q), order(3, q)
    L2, L3 = lcm(P2, o2), lcm(P3, o3)
    for a in range(a0 % P2, L2, P2):
        pa = pow(2, a, q)
        for b in range(b0 % P3, L3, P3):
            H = (pa + pow(3, b, q) - 2) % q
            if H == 0 or pow(H, (q - 1) // 3, q) == 1:
                return True
    return False


def main():
    for q in (Q1, Q2):
        print(f"q={q}:")
        for a0, b0 in CLASSES:
            print(f"  {(a0, b0)}: {'survives' if survives(q, a0, b0) else 'KILLED'}")


if __name__ == "__main__":
    main()
