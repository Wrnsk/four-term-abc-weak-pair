"""Search H=2^a+3^b-2 for an odd k-th power H=p^k."""

from math import gcd
import sys


def iroot(n: int, k: int) -> int:
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // (x ** (k - 1))) // k
        if y >= x:
            break
        x = y
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def search(k: int, a_max: int, b_max: int):
    out = []
    for a in range(2, a_max + 1, 2):
        p2 = 1 << a
        for b in range(1, b_max + 1):
            H = p2 + 3 ** b - 2
            if H % 2 == 0 or H % 3 == 0:
                continue
            x = iroot(H, k)
            if x ** k == H:
                out.append((a, b, H, x))
    return out


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    a_max = int(sys.argv[2]) if len(sys.argv) > 2 else 500
    b_max = int(sys.argv[3]) if len(sys.argv) > 3 else 500
    sols = search(k, a_max, b_max)
    print(f"k={k}, a<={a_max}, b<={b_max}: {len(sols)} solutions")
    for a, b, H, x in sols:
        print(f"a={a} b={b} H={H} x={x} gcd(H,6)={gcd(H,6)}")
