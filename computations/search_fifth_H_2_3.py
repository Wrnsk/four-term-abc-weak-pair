"""Search H=2^a+3^b-2 for a perfect fifth power."""

from math import gcd
import sys


def iroot5(n: int) -> int:
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 4) // 5)
    while True:
        y = (4 * x + n // (x ** 4)) // 5
        if y >= x:
            break
        x = y
    while (x + 1) ** 5 <= n:
        x += 1
    while x ** 5 > n:
        x -= 1
    return x


def search(a_max: int, b_max: int):
    out = []
    for a in range(2, a_max + 1, 2):
        p2 = 1 << a
        for b in range(1, b_max + 1):
            H = p2 + 3 ** b - 2
            if H % 2 == 0 or H % 3 == 0:
                continue
            x = iroot5(H)
            if x ** 5 == H:
                out.append((a, b, H, x))
    return out


if __name__ == "__main__":
    a_max = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    b_max = int(sys.argv[2]) if len(sys.argv) > 2 else 500
    sols = search(a_max, b_max)
    print(f"a<={a_max}, b<={b_max}: {len(sols)} fifth powers")
    for a, b, H, x in sols:
        print(f"a={a} b={b} H={H} x={x} gcd(H,6)={gcd(H,6)}")
