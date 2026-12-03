"""Search for valid families with exponent K = log(R_bc)/log(R) > 2.

H1 family:   (1,1,H,-A,-B),  H = A+B-2,
             R = 6 rad(H), R_bc = rad(H) rad(A+B),
             K = 1 + log(rad(A+B)/6)/log(6 rad(H)).
H1_0 family: (1,-1,H,-A,-B), H = A+B,
             K = 1 + log(rad(A+B+1)/6)/log(6 rad(H)).

Only pairs with H off all small pairs are reported.
"""

import random
from math import gcd, log

random.seed(1)

SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a % n == 0:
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


def pollard(n):
    if n % 2 == 0:
        return 2
    while True:
        c = random.randrange(1, n)
        x = random.randrange(0, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d


def factor(n, out):
    if n == 1:
        return
    if is_prime(n):
        out.append(n)
        return
    d = pollard(n)
    factor(d, out)
    factor(n // d, out)


def rad(n):
    fs = []
    factor(n, fs)
    r = 1
    for p in set(fs):
        r *= p
    return r


def T(H, tau=0.5):
    return H / (2.718281828459045 ** ((log(H)) ** tau))


def main():
    rows = []
    for a in range(2, 41):
        for b in range(1, 41):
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
                rH, rS = rad(H), rad(S)
                R, Rbc = 6 * rH, rH * rS
                K = log(Rbc) / log(R)
                Q = Rbc / (R * R)
                rows.append((Q, K, kind, a, b, H, minpair, R, Rbc, rH, rS))
    rows.sort(reverse=True)
    print("# Q  K  family a b H minpair R Rbc radH radS")
    for row in rows[:20]:
        print(" ".join(str(x) for x in row))


if __name__ == "__main__":
    main()
