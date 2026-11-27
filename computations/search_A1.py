"""
Search for quintuples (x_1,...,x_5) with:
  - pairwise coprime, non-zero, sum = 0
  - H = max|x_i| attained on I = {1,2,3} (the triple side), not on J = {4,5}
  - z = x_1 + x_2 + x_3 small in the sense of condition (c) of note 06
and check which of the relaxations A1', A1'', A1''' of A1 tend to hold.
"""

from math import gcd, log, sqrt, exp
from itertools import product
from collections import Counter


def log_k_star(t, k):
    """Truncated iterated log: max(log_k(t), 1), or 1 if undefined."""
    val = t
    for _ in range(k):
        if val <= 0:
            return 1
        val = log(val)
        if val < 1:
            return 1
    return val


def rad(n):
    n = abs(n)
    if n == 0:
        return 0
    r = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        r *= n
    return r


def pairwise_coprime(nums):
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            if gcd(nums[i], nums[j]) != 1:
                return False
    return True


def threshold(H, tau):
    """H / exp((log H)^tau * sqrt(log_2^*(H)))."""
    L = log_k_star(H, 2)
    return H / exp((log(H)) ** tau * sqrt(L))


def search(B, max_z, tau, require_c=True):
    """
    Enumerate quintuples with |x_i| <= B, |z| <= max_z,
    H attained on I = {1,2,3}, all coprime, sum = 0.

    If require_c, only keep those satisfying condition (c).
    Returns a list of tuples (x1,x2,x3,x4,x5, H, z).
    """
    results = []
    for x1, x2, x3 in product(range(-B, B + 1), repeat=3):
        if 0 in (x1, x2, x3):
            continue
        z = x1 + x2 + x3
        if z == 0 or abs(z) > max_z:
            continue
        if not pairwise_coprime([x1, x2, x3]):
            continue
        H_I = max(abs(x1), abs(x2), abs(x3))
        # x4 + x5 = -z, max(|x4|,|x5|) < H_I
        for x5 in range(-H_I + 1, H_I):
            if x5 == 0:
                continue
            x4 = -z - x5
            if x4 == 0 or abs(x4) >= H_I:
                continue
            if not pairwise_coprime([x1, x2, x3, x4, x5]):
                continue
            H = H_I  # since H_I > |x4|, |x5|
            if require_c and abs(z) > threshold(H, tau):
                continue
            results.append((x1, x2, x3, x4, x5, H, z))
    return results


def analyze(q):
    x1, x2, x3, x4, x5, H, z = q
    I = [x1, x2, x3]
    R = rad(x1) * rad(x2) * rad(x3) * rad(x4) * rad(x5)
    # A1': z coprime to each x in I
    a1_prime = all(gcd(z, xi) == 1 for xi in I)
    # A1'': small pair in I (relative to H, as in Theorem 1.6)
    min_pair_I = min(abs(I[0] + I[1]), abs(I[0] + I[2]), abs(I[1] + I[2]))
    a1_double_prime = min_pair_I <= threshold(H, 1)  # τ = 1 for the original
    # A1''': rad(z) | R
    # Additional stronger conditions
    rz = rad(z)
    a1_triple_prime = (R % rz == 0) if rz > 0 else False
    a1_rad_z_in_pair = (rad(x4 * x5) % rz == 0) if rz > 0 else False
    a1_z_divides_pair = (x4 * x5 % z == 0) if z != 0 else False
    a1_rad_z_in_triple = (rad(x1 * x2 * x3) % rz == 0) if rz > 0 else False
    return {
        "a1_prime": a1_prime,
        "a1_double_prime": a1_double_prime,
        "a1_triple_prime": a1_triple_prime,
        "min_pair_I": min_pair_I,
        "R": R,
        "rad_z": rz,
        "a1_rad_z_in_pair": a1_rad_z_in_pair,
        "a1_z_divides_pair": a1_z_divides_pair,
        "a1_rad_z_in_triple": a1_rad_z_in_triple,
    }


if __name__ == "__main__":
    # --- Configuration ---
    B = 30          # |x_i| bound; increase for more data ; 30/100/200
    max_z = 5       # |z| bound
    tau = 0.5       # condition parameter (tau=1 is too restrictive)
    # ---------------------

    print(f"Search: B={B}, max_z={max_z}, tau={tau}")
    results = search(B, max_z, tau, require_c=True)
    print(f"Quintuples satisfying (c): {len(results)}")

    if results:
        stats = Counter()
        for q in results:
            a = analyze(q)
            stats["total"] += 1
            if a["a1_prime"]:
                stats["a1_prime"] += 1
            if a["a1_double_prime"]:
                stats["a1_double_prime"] += 1
            if a["a1_triple_prime"]:
                stats["a1_triple_prime"] += 1
            if a["a1_rad_z_in_pair"]:
                stats["a1_rad_z_in_pair"] += 1
            if a["a1_z_divides_pair"]:
                stats["a1_z_divides_pair"] += 1
            if a["a1_rad_z_in_triple"]:
                stats["a1_rad_z_in_triple"] += 1
        print("\n=== Statistics (condition (c) satisfied) ===")
        for k, v in sorted(stats.items()):
            print(f"  {k}: {v}")
        print("\nSample quintuples (x1..x5, H, z, min_pair_I):")
        for q in results[:15]:
            a = analyze(q)
            print(f"  {q[:5]}  H={q[5]}  z={q[6]}  min_pair_I={a['min_pair_I']}")

    # --- Near-miss analysis (no condition (c)) ---
    print("\n=== Near-miss analysis (|z| <= max_z, no (c)) ===")
    near = search(B, max_z, tau, require_c=False)
    print(f"Quintuples found: {len(near)}")
    stats_near = Counter()
    for q in near:
        a = analyze(q)
        stats_near["total"] += 1
        if a["a1_prime"]:
            stats_near["a1_prime"] += 1
        if a["a1_double_prime"]:
            stats_near["a1_double_prime"] += 1
        if a["a1_triple_prime"]:
            stats_near["a1_triple_prime"] += 1
        if a["a1_rad_z_in_pair"]:
            stats_near["a1_rad_z_in_pair"] += 1
        if a["a1_z_divides_pair"]:
            stats_near["a1_z_divides_pair"] += 1
        if a["a1_rad_z_in_triple"]:
            stats_near["a1_rad_z_in_triple"] += 1
    for k, v in sorted(stats_near.items()):
        print(f"  {k}: {v}")
