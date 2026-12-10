"""Project R: squarefull part of H = 2^a + 3^b.

For each pair (a,b), compute a lower bound

    Z_lb(H) = product_{p^e || H, e>=2} p^(e-1)

using only primes p <= P_MAX (no full factorization).  Then
H / rad(H) >= Z_lb(H), with equality if all remaining prime factors
are squarefree.

The script records:
  * largest Z_lb;
  * largest squarefull exponent log(Z_lb)/log(H);
  * the valuation pattern for small primes.

It also marks whether the tuple (1,-1,H,-2^a,-3^b) is a valid
zero-pair example (no nonzero pair below T(H)).
"""

from __future__ import annotations

import math
import sys
from pathlib import Path


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(n + 1) if sieve[i]]


def T(H: int, tau: float = 0.5) -> float:
    lh = math.log(H)
    return H / math.exp((lh ** tau) * math.log(max(lh, math.e)))


def main() -> None:
    a_max = int(sys.argv[1]) if len(sys.argv) > 1 else 220
    b_max = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    p_max = int(sys.argv[3]) if len(sys.argv) > 3 else 150
    bits_max = int(sys.argv[4]) if len(sys.argv) > 4 else 330
    ps = primes_upto(p_max)
    out_path = Path(__file__).with_name("results_squarefull_2_3.txt")

    rows = []
    for a in range(2, a_max + 1):
        A = 1 << a
        for b in range(1, b_max + 1):
            B = 3 ** b
            H = A + B
            if H.bit_length() > bits_max:
                break
            zlb = 1
            pattern = []
            h = H
            for p in ps:
                if h % p:
                    continue
                e = 0
                while h % p == 0:
                    h //= p
                    e += 1
                if e >= 2:
                    zlb *= p ** (e - 1)
                    pattern.append((p, e))
            if zlb <= 1:
                continue
            # validity of the zero-pair tuple
            minpair = min(B, A, H + 1, A - 1, B - 1, abs(A - B))
            valid = minpair > T(H)
            rows.append((zlb, H, a, b, pattern, valid, minpair))

    rows.sort(key=lambda r: (r[0], r[1]), reverse=True)
    with out_path.open("w", encoding="utf-8") as f:
        f.write("# Z_lb  H  a  b  pattern  valid  minpair\n")
        for zlb, H, a, b, pattern, valid, minpair in rows:
            f.write(f"{zlb}\t{H}\t{a}\t{b}\t{pattern}\t{int(valid)}\t{minpair}\n")

    print(f"pairs with Z_lb>1: {len(rows)}; written {out_path}")
    print("\nTop 30 by Z_lb:")
    for zlb, H, a, b, pattern, valid, _ in rows[:30]:
        expo = math.log(zlb) / math.log(H)
        print(f"Z={zlb:.4g} H~2^{H.bit_length()} a={a} b={b} "
              f"expo={expo:.4f} valid={int(valid)} pattern={pattern}")

    rows2 = sorted(rows, key=lambda r: math.log(r[0]) / math.log(r[1]), reverse=True)
    print("\nTop 30 by log Z_lb / log H:")
    for zlb, H, a, b, pattern, valid, _ in rows2[:30]:
        expo = math.log(zlb) / math.log(H)
        print(f"expo={expo:.4f} Z={zlb:.4g} bits={H.bit_length()} "
              f"a={a} b={b} valid={int(valid)} pattern={pattern}")


if __name__ == "__main__":
    main()
