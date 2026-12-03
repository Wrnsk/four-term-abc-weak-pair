"""Q scan for mixed smooth pairs (2^a,3^b), (2^a,5^c), (3^a,5^c).

H1:   (1,1,H,-A,-B),  H=A+B-2,  Q=rad(A+B)/(36 rad(H)).
H1_0: (1,-1,H,-A,-B), H=A+B,    Q=rad(A+B+1)/(36 rad(H)).
"""

from math import gcd, log

from search_H1_2_exponent import rad, T


def pairs():
    for a in range(2, 51):
        for b in range(1, 51):
            yield 2 ** a, 3 ** b, f"2^{a},3^{b}"
    for a in range(2, 51):
        for c in range(1, 26):
            yield 2 ** a, 5 ** c, f"2^{a},5^{c}"
    for a in range(1, 36):
        for c in range(1, 26):
            yield 3 ** a, 5 ** c, f"3^{a},5^{c}"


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
