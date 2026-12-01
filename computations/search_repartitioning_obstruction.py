"""Search for repartitioning obstructions under the actual (W) threshold.

Tuple x1,...,x5 pairwise coprime, sum 0, H=|x1|=max|xi|.  A partition
with H on the triple side exists if some pair among {2,3,4,5} has sum
<= H/exp((log H)^tau * sqrt(log_2^*(H))).  We check whether some pair
containing x1 also satisfies the same threshold.
"""

from math import gcd, log, exp, sqrt
from itertools import combinations

N = 25
TAUS = (0.5, 1.0, 2.0)


def log_star2(H):
    if H <= 1:
        return 1.0
    return max(log(log(H)), 1.0)


def threshold(H, tau):
    return H / exp((log(H)) ** tau * sqrt(log_star2(H)))


def coprime(a, b):
    return gcd(abs(a), abs(b)) == 1


def main():
    for tau in TAUS:
        obstructions = 0
        examples = []
        for x1 in range(2, N + 1):
            H = x1
            thr = threshold(H, tau)
            for x2 in range(-N, N + 1):
                if x2 == 0:
                    continue
                for x3 in range(-N, N + 1):
                    if x3 == 0:
                        continue
                    for x4 in range(-N, N + 1):
                        if x4 == 0:
                            continue
                        x5 = -(x1 + x2 + x3 + x4)
                        if x5 == 0 or abs(x5) > N:
                            continue
                        xs = (x1, x2, x3, x4, x5)
                        if max(abs(x) for x in xs) != H:
                            continue
                        if any(not coprime(xs[i], xs[j])
                               for i, j in combinations(range(5), 2)):
                            continue
                        small_other = any(
                            abs(xs[i] + xs[j]) <= thr
                            for i, j in combinations(range(1, 5), 2)
                        )
                        if not small_other:
                            continue
                        small_with_max = any(
                            abs(x1 + xs[k]) <= thr for k in range(1, 5)
                        )
                        if not small_with_max:
                            obstructions += 1
                            if len(examples) < 5:
                                examples.append((xs, H, thr))
        print(f"tau={tau}: obstructions={obstructions}")
        for xs, H, thr in examples:
            print("  ", xs, "H=", H, "thr=", round(thr, 4),
                  "small other:",
                  [(i, j, xs[i] + xs[j])
                   for i, j in combinations(range(1, 5), 2)
                   if abs(xs[i] + xs[j]) <= thr])


if __name__ == "__main__":
    main()
