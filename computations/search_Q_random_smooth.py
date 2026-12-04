"""Random smooth-pair falsification scan for Q>793.

Generate random S-smooth A,B (S={2,3,5,7,11,13}), form
  H1:   H=A+B-2, S=H+2, Q=rad(S)/(36 rad(H));
  H1_0: H=A+B,   S=H+1, Q=rad(S)/(36 rad(H)).
Only candidates whose partial radical can support Q>793 are fully
factored.
"""

import random
from math import gcd, log

from search_H1_2_exponent import rad, T

random.seed(20261204)
PRIMES = [2, 3, 5, 7, 11, 13]
SIEVE_LIMIT = 10 ** 6


def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(n + 1) if is_p[i]]


SMALL = sieve(SIEVE_LIMIT)
TARGET = 793.0
LIMIT = 10 ** 12


def partial_rad(n):
    r = 1
    for p in SMALL:
        if p * p > n:
            break
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
    return r, n


def rand_smooth_on(ps):
    x = 1
    for p in ps:
        x *= p ** random.randint(0, 25)
    return x


def rand_smooth_pair():
    while True:
        sa = [p for p in PRIMES if random.random() < 0.5]
        sb = [p for p in PRIMES if p not in sa]
        A = rand_smooth_on(sa)
        B = rand_smooth_on(sb)
        if LIMIT // 100 <= A <= LIMIT and LIMIT // 100 <= B <= LIMIT:
            return A, B


def main():
    top = []
    tried = 0
    candidates = 0
    for _ in range(200000):
        A, B = rand_smooth_pair()
        if A < 4 or B < 4:
            continue
        for kind in ("H1", "H1_0"):
            H = A + B - 2 if kind == "H1" else A + B
            if gcd(H, A) != 1 or gcd(H, B) != 1:
                continue
            if kind == "H1":
                minpair = min(B - 2, A - 2, H + 1)
                S = A + B
            else:
                minpair = min(B, A, H + 1, A - 1, B - 1, abs(A - B))
                S = A + B + 1
            if minpair <= T(H):
                continue
            tried += 1
            rA, rB = rad(A), rad(B)
            _, cof = partial_rad(H)
            if cof > S / (TARGET * rA * rA * rB * rB):
                continue
            candidates += 1
            rH, rS = rad(H), rad(S)
            R, Rbc = rH * rA * rB, rH * rS
            Q = Rbc / (R * R)
            top.append((Q, kind, A, B, H, minpair, R, Rbc, rH, rS))
            top.sort(reverse=True)
            top = top[:20]
    print(f"# valid pairs: {tried}, full-factor candidates: {candidates}")
    print("# Q kind A B H minpair R Rbc radH radS")
    for row in top:
        print(" ".join(str(x) for x in row))


if __name__ == "__main__":
    main()
