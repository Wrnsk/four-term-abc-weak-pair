"""Enumerate x with x^2+2 S-smooth for S={2,3,17,41}.

This is the Ramanujan-Nagell-type equation behind the square examples
of family B (notes 19/24).  The list is complete up to LIMIT because
we enumerate all S-smooth y <= LIMIT and test y-2 for a square.

For each solution we print x, y=x^2+2, the factorizations, and (when
H=2x^2+3 is prime) the family-B ratio.
"""

from math import isqrt

S = (2, 3, 17, 41)
LIMIT = 10 ** 16

MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        a %= n
        if a == 0:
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


def factor(n: int):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def rad(n: int) -> int:
    r = 1
    for p in factor(n):
        r *= p
    return r


def smooth_values():
    vals = []

    def rec(i: int, y: int):
        if i == len(S):
            vals.append(y)
            return
        p = S[i]
        z = y
        while z <= LIMIT:
            rec(i + 1, z)
            z *= p

    rec(0, 1)
    return sorted(set(vals))


def main():
    vals = smooth_values()
    print(f"# S-smooth y up to {LIMIT}: {len(vals)}")
    sols = []
    for y in vals:
        if y < 3:
            continue
        x = isqrt(y - 2)
        if x * x + 2 == y:
            sols.append((x, y))
    print(f"# solutions x^2+2=y: {len(sols)}")
    for x, y in sols:
        H = 2 * x * x + 3
        line = f"x={x:8d} y={y:16d} x_factors={factor(x)} y_factors={factor(y)}"
        if is_prime(H):
            r1 = rad(2 * (x * x + 1))
            rx = rad(x)
            ry = rad(y)
            line += f" H={H} prime ratio={r1/(rx*ry):.6f}"
        else:
            line += f" H={H} (not prime)"
        print(line)


if __name__ == "__main__":
    main()
