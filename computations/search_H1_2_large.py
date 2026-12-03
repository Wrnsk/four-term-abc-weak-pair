"""Larger-range Q scan: H1 and H1_0 families with a,b <= 50."""

from math import gcd, log

from search_H1_2_exponent import rad, T


def main():
    rows = []
    for a in range(2, 51):
        for b in range(1, 51):
            A, B = 2 ** a, 3 ** b
            for kind in ("H1", "H1_0"):
                H = A + B - 2 if kind == "H1" else A + B
                if gcd(H, A) != 1 or gcd(H, B) != 1 or gcd(A, B) != 1:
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
                rows.append((Q, kind, a, b, H, minpair, R, Rbc, rH, rS))
    rows.sort(reverse=True)
    print("# Q  family a b H minpair R Rbc radH radS")
    for row in rows[:20]:
        print(" ".join(str(x) for x in row))


if __name__ == "__main__":
    main()
