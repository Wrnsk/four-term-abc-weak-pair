"""Search H1_0_2 records for the zero-pair family.

Family (note 38):
    A = 2^a, B = 3^b, H = A + B,
    tuple = (1, -1, H, -A, -B).
Then R = 6*rad(H), R_bc^+ = rad(H)*rad(H+1), and

    Q = R_bc^+ / R^2 = rad(H+1) / (36*rad(H)).

Linear H1_0 (rad(H+1)/6 bounded) is false; the quadratic H1_0_2
(Q bounded) is open.  This script records large Q and large linear
ratios.

Uses deterministic Miller-Rabin for n < 2^64 and probabilistic
Miller-Rabin + Pollard Rho above that, with a per-number time limit.
"""

from __future__ import annotations

import math
import random
import sys
import time
from pathlib import Path

random.seed(12345)

SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                53, 59, 61, 67, 71, 73, 79, 83, 89, 97]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Enough bases for 64-bit; extra bases for larger n.
    bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    if n >= 2**64:
        bases += [41, 43, 47, 53, 59, 61, 67, 71]
    for a in bases:
        if a % n == 0:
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


def pollard_rho(n: int, deadline: float) -> int | None:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    while time.time() < deadline:
        c = random.randrange(1, n)
        x = random.randrange(0, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            if time.time() >= deadline:
                return None
        if d != n:
            return d
    return None


def factor(n: int, timeout: float = 2.0) -> list[int] | None:
    if n == 1:
        return []
    deadline = time.time() + timeout
    out: list[int] = []
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            out.append(m)
            continue
        # strip small primes first
        for p in SMALL_PRIMES:
            if m % p == 0:
                out.append(p)
                stack.append(m // p)
                break
        else:
            d = pollard_rho(m, deadline)
            if d is None:
                return None
            stack.append(d)
            stack.append(m // d)
    out.sort()
    return out


def rad_from_factors(fs: list[int]) -> int:
    r = 1
    for p in sorted(set(fs)):
        r *= p
    return r


def T(H: int, tau: float = 0.5) -> float:
    # log2*(H) = max(log(H),1); for large H just log(H).
    return H / math.exp((math.log(H)) ** tau * math.log(max(math.log(H), math.e)))


def main() -> None:
    max_bits = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    per_factor_timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 1.5
    out_path = Path(__file__).with_name("results_H1_0_2.txt")

    rows = []
    skipped = 0
    t0 = time.time()
    for a in range(2, 161, 2):
        A = 1 << a
        for b in range(1, 101):
            B = 3 ** b
            H = A + B
            if H.bit_length() > max_bits:
                break
            fH = factor(H, per_factor_timeout)
            fH1 = factor(H + 1, per_factor_timeout)
            if fH is None or fH1 is None:
                skipped += 1
                continue
            radH = rad_from_factors(fH)
            radH1 = rad_from_factors(fH1)
            if radH * radH1 != radH * radH1:
                pass
            Q = radH1 / (36.0 * radH)
            linear = radH1 / 6.0
            minpair = min(B, A, H + 1, A - 1, B - 1, abs(A - B))
            valid = minpair > T(H)
            rows.append((Q, linear, a, b, H, radH, radH1, valid, minpair))
            if len(rows) % 200 == 0:
                print(f"[scan] a={a} b={b} rows={len(rows)} "
                      f"skipped={skipped} t={time.time()-t0:.1f}s",
                      flush=True)

    rows.sort(reverse=True)
    with out_path.open("w", encoding="utf-8") as f:
        f.write("# Q=rad(H+1)/(36rad(H))  linear=rad(H+1)/6  a b H rad(H) rad(H+1) valid minpair\n")
        for Q, linear, a, b, H, radH, radH1, valid, minpair in rows:
            f.write(f"{Q:.10g}\t{linear:.10g}\t{a}\t{b}\t{H}\t{radH}\t{radH1}\t"
                    f"{int(valid)}\t{minpair}\n")

    print(f"\nscanned {len(rows)} valid-factorizations, skipped {skipped}, "
          f"time {time.time()-t0:.1f}s")
    print("\nTop 25 by Q:")
    print("Q\tlinear\ta\tb\tH\tvalid")
    for Q, linear, a, b, H, radH, radH1, valid, minpair in rows[:25]:
        print(f"{Q:.6g}\t{linear:.6g}\t{a}\t{b}\t{H}\t{int(valid)}")
    print(f"\nwritten {out_path}")


if __name__ == "__main__":
    main()
