"""Search H = 2^a + 3^b - 2 for a perfect cube.

For an odd perfect power H=p^k we must have k odd, p=2 mod 3, and
a=0 mod 6 (mod 9).  This script handles k=3 and uses cube-residue
filters modulo 7*13*19 before an integer cube root.
"""

from math import gcd
import sys


def iroot3(n: int) -> int:
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def period(base: int, mod: int) -> int:
    x = 1
    for k in range(1, mod * mod + 1):
        x = (x * base) % mod
        if x == 1:
            return k
    raise RuntimeError("period")


def make_filter(mod: int):
    p2 = period(2, mod)
    p3 = period(3, mod)
    pow2 = [pow(2, i, mod) for i in range(p2)]
    pow3 = [pow(3, i, mod) for i in range(p3)]
    cubes = {pow(x, 3, mod) for x in range(mod)}
    return p2, p3, pow2, pow3, cubes


def search(a_max: int, b_max: int):
    mod = 7 * 13 * 19
    p2, p3, pow2, pow3, cubes = make_filter(mod)
    pow3_full = [1] * (b_max + 1)
    for i in range(1, b_max + 1):
        pow3_full[i] = pow3_full[i - 1] * 3
    found = []
    for a in range(12, a_max + 1, 12):
        p2a = 1 << a
        for b in range(1, b_max + 1):
            # mod 7 forces b = 0 or 2 mod 6; b = 0 gives 7 | H, hence
            # p = 7 and a fixed-S-unit (finite) family.  Only b = 2
            # mod 6 can give an infinite cubic family.
            if b % 6 != 2:
                continue
            if (pow2[a % p2] + pow3[b % p3] - 2) % mod not in cubes:
                continue
            H = p2a + pow3_full[b] - 2
            if H % 2 == 0 or H % 3 == 0:
                continue
            x = iroot3(H)
            if x ** 3 == H:
                found.append((a, b, H, x))
    return found


if __name__ == "__main__":
    a_max = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    b_max = int(sys.argv[2]) if len(sys.argv) > 2 else 500
    sols = search(a_max, b_max)
    print(f"a<={a_max}, b<={b_max}: {len(sols)} cubes")
    for a, b, H, x in sols:
        print(f"a={a} b={b} H={H} x={x} gcd(H,6)={gcd(H,6)}")
