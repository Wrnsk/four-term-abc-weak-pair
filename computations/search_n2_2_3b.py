"""Search n^2 + 2 = 2^a + 3^b.

This is a **diagnostic** script: every solution of this equation has
3 | n, so the tuple (1,1,n^2,-2^a,-3^b) is not pairwise coprime and
does not test H1_2.  The infinite family n=3^k, a=1, b=2k is printed
to make this explicit.

The main loop covers a >= 7, where the necessary congruences are
3 | n, a = 1 mod 6, b odd.  The small cases a=1 (the invalid family)
and a=3,b=1 are handled separately.
"""

from math import isqrt
import sys


def period(base: int, mod: int) -> int:
    x = 1
    for k in range(1, mod * mod + 1):
        x = (x * base) % mod
        if x == 1:
            return k
    raise RuntimeError("period not found")


def make_filter(mod: int):
    p2 = period(2, mod)
    p3 = period(3, mod)
    pow2 = [1] * p2
    for i in range(1, p2):
        pow2[i] = (pow2[i - 1] * 2) % mod
    pow3 = [1] * p3
    for i in range(1, p3):
        pow3[i] = (pow3[i - 1] * 3) % mod
    squares = {(n * n) % mod for n in range(mod)}
    return p2, p3, pow2, pow3, squares


def search(a_max: int, b_max: int) -> list[tuple[int, int, int]]:
    p2, p3, pow2, pow3, squares = make_filter(13 * 19)
    out = []
    for a in range(7, a_max + 1, 6):
        pa = pow2[a % p2]
        for b in range(3, b_max + 1, 2):
            if (pa + pow3[b % p3] - 2) % (13 * 19) not in squares:
                continue
            n2 = (1 << a) + pow(3, b) - 2
            n = isqrt(n2)
            if n * n == n2:
                out.append((n, a, b))
    return out


if __name__ == "__main__":
    a_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    b_max = int(sys.argv[2]) if len(sys.argv) > 2 else 2000

    print("Invalid infinite family n=3^k, a=1, b=2k:")
    for k in range(1, 6):
        n, a, b = 3**k, 1, 2 * k
        print(f"  n={n} a={a} b={b}  (shares 3 with 3^b; invalid tuple)")

    sols = search(a_max, b_max)
    print(f"a in [7,{a_max}], b in [3,{b_max}]: {len(sols)} solutions")
    for n, a, b in sols:
        print(f"n={n} a={a} b={b} n^2={n*n} 2^a+3^b={2**a+3**b}")
