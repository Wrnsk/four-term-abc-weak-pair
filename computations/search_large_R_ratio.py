"""Search for large R''/R on the H-on-I families (large H).

Family A (note 17 prime family, z=2):
    R''/R = 2 * rad(H-2) / (3 * rad((H-1)/2) * rad((H-3)/2)).
Family B (note 18 family, z=-1):
    R''/R = rad(H-1) / (rad((H+1)/2) * rad((H-3)/2)).

If the ratio grows, the hypothesis R'' <= C R fails and the
small-singleton route is dead.  If it stays bounded, that supports the
hypothesis (numerically, not a proof).

Uses a radical sieve, so it reaches much larger H than the
trial-division script check_R_double_prime_ratio.py.
"""

from array import array

N = 10_000_000


def prime_sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return is_p


def radical_sieve(n, is_p):
    rad = array("I", [1]) * (n + 1)
    for p in range(2, n + 1):
        if is_p[p]:
            for m in range(p, n + 1, p):
                rad[m] *= p
    return rad


def main():
    is_p = prime_sieve(N)
    rad = radical_sieve(N, is_p)

    print("Family A: H prime = 5 mod 6, z = 2")
    best = []
    for H in range(11, N + 1, 6):
        if not is_p[H]:
            continue
        denom = 3 * rad[(H - 1) // 2] * rad[(H - 3) // 2]
        ratio = 2 * rad[H - 2] / denom
        best.append((ratio, H, rad[H - 2],
                     rad[(H - 1) // 2] * rad[(H - 3) // 2]))
    best.sort(reverse=True)
    for ratio, H, r2, rd in best[:10]:
        print(f"  H={H:8d} rad(H-2)={r2:8d} "
              f"rad halves={rd:8d} ratio={ratio:10.3f}")
    print(f"  count={len(best)}, max={best[0][0]:.3f} at H={best[0][1]}")

    print("Family B: H = 5 mod 12, z = -1")
    best = []
    for H in range(5, N + 1, 12):
        denom = rad[(H + 1) // 2] * rad[(H - 3) // 2]
        ratio = rad[H - 1] / denom
        best.append((ratio, H, rad[H - 1], denom))
    best.sort(reverse=True)
    for ratio, H, r1, rd in best[:10]:
        print(f"  H={H:8d} rad(H-1)={r1:8d} "
              f"rad halves={rd:8d} ratio={ratio:10.3f}")
    print(f"  count={len(best)}, max={best[0][0]:.3f} at H={best[0][1]}")


if __name__ == "__main__":
    main()
