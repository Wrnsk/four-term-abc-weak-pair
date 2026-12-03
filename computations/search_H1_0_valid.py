"""Valid H1_0 counterexample family.

For even a and suitable b, put

    A = 2^a,  B = 3^b,  H = A+B,
    tuple: (1, -1, H, -A, -B).

The only small pair is (1,-1) with sum 0; H is the maximum and is off
every pair for the tested range (tau=1/2).  Then

    R = 6*rad(H),
    R_bc^+ = rad(H(H+1)) = rad(H)*rad(A+B+1),
    R_bc^+/R = rad(A+B+1)/6.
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
    print("# a  b  H  minpair  T(H)  rad(H+1)  ratio")
    for a, b in PAIRS:
        A = 2 ** a
        B = 3 ** b
        H = A + B
        if gcd(H, A) != 1 or gcd(H, B) != 1 or gcd(A, B) != 1:
            continue
        minpair = min(B, A, H + 1, A - 1, B - 1, abs(A - B))
        if minpair <= T(H):
            continue
        r = rad(H + 1)
        ratio = r / 6
        print(f"{a:3d} {b:3d} {H:12d} {minpair:12d} {T(H):10.1f} "
              f"{r:12d} {ratio:14.2f}")


if __name__ == "__main__":
    main()
