"""Valid H1 counterexample family.

For even a and suitable b, put

    A = 2^a,  B = 3^b,  H = A+B-2,
    tuple: (1, 1, H, -A, -B).

The tuple is pairwise coprime, H is the maximum, the small pair is
(1,1) with sum 2, and all pairs containing H have sum > T(H) for the
tested range (tau=1/2).  Then

    R = 6*rad(H),
    R_bc^+ = rad(H(H+2)) = rad(H)*rad(A+B),
    R_bc^+/R = rad(A+B)/6,
"""

from math import gcd, log

PAIRS = [(a, b) for a in range(2, 32, 2) for b in range(1, 21)]


def T(H, tau=0.5):
    return H / (2.718281828459045 ** ((log(H)) ** tau))


def factor(n):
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


def rad(n):
    r = 1
    for p in factor(n):
        r *= p
    return r


def main():
    print("# a  b  H  minpair  T(H)  rad(A+B)  ratio")
    for a, b in PAIRS:
        A = 2 ** a
        B = 3 ** b
        H = A + B - 2
        if gcd(H, A) != 1 or gcd(H, B) != 1 or gcd(A, B) != 1:
            continue
        minpair = min(B - 2, A - 2, H + 1)
        if minpair <= T(H):
            continue
        r = rad(A + B)
        ratio = r / 6
        print(f"{a:3d} {b:3d} {H:12d} {minpair:12d} {T(H):10.1f} "
              f"{r:12d} {ratio:14.2f}")


if __name__ == "__main__":
    main()
