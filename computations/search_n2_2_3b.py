"""Search n^2 + 2 = 2^a + 3^b.

A solution gives H = n^2 = 2^a + 3^b - 2, hence a candidate for the
H1_2 / URC family with H powerful and H+2 = 2^a + 3^b.
"""

from math import isqrt
import sys


def search(a_max: int, b_max: int) -> list[tuple[int, int, int]]:
    pow2 = [1] * (a_max + 1)
    for a in range(1, a_max + 1):
        pow2[a] = pow2[a - 1] * 2
    pow3 = [1] * (b_max + 1)
    for b in range(1, b_max + 1):
        pow3[b] = pow3[b - 1] * 3

    out = []
    # Necessary conditions: a = 1 mod 6, b odd, b >= 2.
    for a in range(1, a_max + 1, 6):
        p2 = pow2[a]
        for b in range(3, b_max + 1, 2):
            n2 = p2 + pow3[b] - 2
            n = isqrt(n2)
            if n * n == n2:
                out.append((n, a, b))
    return out


if __name__ == "__main__":
    a_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    b_max = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    sols = search(a_max, b_max)
    print(f"a<={a_max}, b<={b_max}: {len(sols)} solutions")
    for n, a, b in sols:
        print(f"n={n} a={a} b={b} n^2={n*n} 2^a+3^b={2**a+3**b}")
