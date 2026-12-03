"""Targeted search for the n=5 zero-pair estimate H1_0.

For pairwise coprime a,b with H=a+b, the H1_0 ratio is

    rad(H(H+1)) / rad(H a b) = rad(H+1) / (rad(a) rad(b)),

because H is coprime to a,b and H,H+1 are coprime.  So large values
require a,b with small radical and H+1 with large radical.

This script generates S-smooth a,b (small radical), precomputes rad(n)
by a sieve, and reports the largest ratios.
"""

from math import gcd

N = 10 ** 6
PRIMES_S = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)

LIMIT = 2 * N + 2
spf = list(range(LIMIT + 1))
for p in range(2, int(LIMIT ** 0.5) + 1):
    if spf[p] == p:
        for m in range(p * p, LIMIT + 1, p):
            if spf[m] == m:
                spf[m] = p

rad = [1] * (LIMIT + 1)
rad[0] = 0
for n in range(2, LIMIT + 1):
    p = spf[n]
    m = n // p
    rad[n] = rad[m] if m % p == 0 else rad[m] * p


def smooth_numbers(limit):
    out = [1]
    for p in PRIMES_S:
        new = []
        for x in out:
            y = x
            while y <= limit:
                new.append(y)
                y *= p
        out = new
    return sorted(set(out))


def main():
    sm = smooth_numbers(N)
    print(f"# {len(sm)} S-smooth numbers up to {N}")
    best = []
    for i, a in enumerate(sm):
        if a < 1:
            continue
        for b in sm[i:]:
            if a + b > 2 * N:
                continue
            if gcd(a, b) != 1:
                continue
            H = a + b
            if H < 2:
                continue
            den = rad[a] * rad[b]
            ratio = rad[H + 1] / den
            best.append((ratio, a, b, H, rad[a], rad[b], rad[H + 1]))
    best.sort(reverse=True)
    print(f"# pairs: {len(best)}")
    for r, a, b, H, ra, rb, rh in best[:25]:
        print(f"  a={a:9d} b={b:9d} H={H:9d} rad(a)={ra:8d} "
              f"rad(b)={rb:8d} rad(H+1)={rh:12d} ratio={r:10.4f}")


if __name__ == "__main__":
    main()
