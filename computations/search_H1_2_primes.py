"""Q scan for smooth pairs involving 7 and 11.

H1:   (1,1,H,-A,-B),  H=A+B-2,  Q=rad(A+B)/(36 rad(H)).
H1_0: (1,-1,H,-A,-B), H=A+B,    Q=rad(A+B+1)/(36 rad(H)).
"""

from math import gcd, log

from search_H1_2_exponent import rad, T

BASES = [(2, 2, 50), (3, 1, 40), (5, 1, 25), (7, 1, 20), (11, 1, 15)]


def pairs():
    for i, (p, lo, hi) in enumerate(BASES):
        for j, (q, lo2, hi2) in enumerate(BASES):
            if i >= j:
                continue
            for e in range(lo, hi + 1):
                for f in range(lo2, hi2 + 1):
                    yield p ** e, q ** f, f"{p}^{e},{q}^{f}"


def main():
    rows = []
    for A, B, label in pairs():
        if gcd(A, B) != 1:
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
            rH, rS = rad(H), rad(S)
            R, Rbc = 6 * rH, rH * rS
            Q = Rbc / (R * R)
            rows.append((Q, kind, label, H, minpair, R, Rbc, rH, rS))
    rows.sort(reverse=True)
    print("# Q family kind H minpair R Rbc radH radS")
    for row in rows[:25]:
        print(" ".join(str(x) for x in row))


if __name__ == "__main__":
    main()
