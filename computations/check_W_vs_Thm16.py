"""
Check that the weakened pair condition (W) of notes/04_four_term_weakened.md
is *strictly* weaker than the hypothesis of Theorem 1.6 of
Pasten--Sepulveda-Manso (arXiv:2406.05083).

For an admissible quadruple q = (x1,x2,x3,x4) (non-zero, pairwise coprime,
sum = 0) put

    H = max |x_j|,              m = min_{i<j} |x_i + x_j|,
    L = log_2^*(H).

The two hypotheses are:

    (W)      m <= H / exp( (log H)^tau * sqrt(L) )          [note 04]
    (W_0)    m <= H / exp( (log H)^tau )                    [note 08, alpha=0]
    (T1.6)   m <= H / exp( (log H)^tau * L )                [Theorem 1.6]

For a *fixed* tau, (W) is weaker.  Theorem 1.6 itself says "for some tau > 0",
so its hypothesis class is the union over tau > 0, i.e. (since the RHS is
increasing as tau -> 0+)

    T1.6(some tau)   <=>   m <  H / exp(L),
    (W)(some tau)    <=>   m <  H / exp(sqrt(L)).

Thus a quadruple is outside Theorem 1.6 for *every* tau iff
m >= H/exp(L) (equality already fails for every tau > 0); it satisfies
(W) for *some* tau iff m < H/exp(sqrt(L)).  The interval

    H/exp(L)  <=  m  <  H/exp(sqrt(L))                      (GAP)

is non-empty exactly when L > 1, i.e. H > e^e.  (In the explicit examples
below the inequality on the left is strict.)

This script
  * verifies two explicit examples (one for fixed tau = 1/2, one in the GAP
    hence outside Theorem 1.6 for every tau);
  * re-checks, for the examples, that the Step-1 reduction of note 04 really
    produces a pairwise coprime triple (a,b,c) with a+b=c=H, R' = rad(bc) | R;
  * searches the family (1, m, H-m-1, -H) for further examples.

All logarithms are computed with Decimal at 80 significant digits, so the
comparisons near the thresholds are reliable.

Usage:
    python check_W_vs_Thm16.py
"""

from decimal import Decimal, getcontext
from math import gcd

getcontext().prec = 80

D1 = Decimal(1)
D05 = Decimal("0.5")


# --------------------------------------------------------------------------
# exact arithmetic helpers
# --------------------------------------------------------------------------

def pairwise_coprime(nums):
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            if gcd(nums[i], nums[j]) != 1:
                return False
    return True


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


def pair_sums(q):
    x1, x2, x3, x4 = q
    return [
        x1 + x2, x3 + x4,
        x1 + x3, x2 + x4,
        x1 + x4, x2 + x3,
    ]


def min_pair_sum(q):
    return min(abs(s) for s in pair_sums(q))


def H_of(q):
    return max(abs(x) for x in q)


# --------------------------------------------------------------------------
# truncated iterated logarithms and thresholds
# --------------------------------------------------------------------------

def log_star(t, k):
    """log_k^*(t) = max(log_k(t), 1) with -infinity for undefined values."""
    v = Decimal(t)
    for _ in range(k):
        if v <= 0:
            return D1
        v = v.ln()
        if v < 1:
            return D1
    return v


def log2_star(H):
    return log_star(H, 2)


def _pow_log(H, tau):
    """(log H)^tau = exp(tau * log log H), for H > 1."""
    lh = Decimal(H).ln()
    return (Decimal(tau) * lh.ln()).exp()


def _pow_L(H, alpha):
    """(log_2^*(H))^alpha."""
    L = log2_star(H)
    if alpha == 1:
        return L
    return (Decimal(alpha) * L.ln()).exp()


def threshold(H, tau, alpha):
    """H / exp( (log H)^tau * (log_2^*(H))^alpha )."""
    expo = _pow_log(H, tau) * _pow_L(H, alpha)
    return Decimal(H) / expo.exp()


def threshold_sup(H, alpha):
    """Limit of threshold(H, tau, alpha) as tau -> 0+."""
    return Decimal(H) / _pow_L(H, alpha).exp()


# --------------------------------------------------------------------------
# verification of a single quadruple
# --------------------------------------------------------------------------

def check_quad(q, name=""):
    assert all(x != 0 for x in q), f"{name}: zero entry"
    assert sum(q) == 0, f"{name}: sum != 0"
    assert pairwise_coprime(q), f"{name}: not pairwise coprime"
    H = H_of(q)
    m = min_pair_sum(q)
    R = rad(q[0] * q[1] * q[2] * q[3])
    return H, m, R


def verify_reduction(q, name=""):
    """Re-check the Step-1 reduction of note 04 for a pair attaining m.

    Returns the triple (a,b,c) and R' = rad(bc), and checks a+b=c=H,
    pairwise coprimality and R' | R.
    """
    H = H_of(q)
    best = None
    for i in range(4):
        for j in range(i + 1, 4):
            s = abs(q[i] + q[j])
            if best is None or s < best[0]:
                best = (s, i, j)
    y, i, j = best
    # the two indices outside the pair
    rest = [k for k in range(4) if k != i and k != j]
    assert len(rest) == 2
    # H is attained either on the pair or on the complement
    a, b, c = y, H - y, H
    assert a > 0 and b > 0 and c > 0
    assert a + b == c
    assert pairwise_coprime([a, b, c]), f"{name}: triple not coprime: {(a,b,c)}"
    R = rad(q[0] * q[1] * q[2] * q[3])
    Rp = rad(b * c)
    assert R % Rp == 0, f"{name}: R' does not divide R"
    return (a, b, c), Rp


def report(q, tau, name=""):
    H, m, R = check_quad(q, name)
    L = log2_star(H)
    tw = threshold(H, tau, D05)
    tw0 = threshold(H, tau, Decimal(0))
    tt = threshold(H, tau, D1)
    tw_sup = threshold_sup(H, D05)
    tt_sup = threshold_sup(H, D1)
    (a, b, c), Rp = verify_reduction(q, name)

    print(f"--- {name} ---")
    print(f"  quadruple          = {q}")
    print(f"  H                  = {H}")
    print(f"  min pair sum m     = {m}")
    print(f"  log_2^*(H)         = {L}")
    print(f"  R = rad(product)   = {R}")
    print(f"  tau                = {tau}")
    print(f"  (W) threshold      = {tw}")
    print(f"  (W_0) threshold    = {tw0}   (alpha=0; {'YES' if m <= tw0 else 'no'})")
    print(f"  T1.6 threshold     = {tt}")
    print(f"  sup_tau T1.6       = {tt_sup}")
    print(f"    (m < this <=> T1.6 for some tau;  m >= this <=> fails for every tau)")
    print(f"  sup_tau (W)        = {tw_sup}   (m < this  <=>  (W) for some tau)")
    print(f"  (W) at this tau    : {'YES' if m <= tw else 'no'}   "
          f"(m/threshold = {Decimal(m)/tw:.6f})")
    print(f"  T1.6 at this tau   : {'YES' if m <= tt else 'no'}   "
          f"(m/threshold = {Decimal(m)/tt:.6f})")
    print(f"  T1.6 for some tau  : {'YES' if m < tt_sup else 'NO'}")
    print(f"  T1.6 fails for every tau : {'YES' if m >= tt_sup else 'no'}")
    print(f"  (W) for some tau   : {'YES' if m < tw_sup else 'no'}")
    print(f"  Step-1 triple      = {a} + {b} = {c} = H,  R' = rad(bc) = {Rp}, R' | R")
    print()
    return {
        "H": H, "m": m, "L": L,
        "tw": tw, "tt": tt, "tw_sup": tw_sup, "tt_sup": tt_sup,
    }


# --------------------------------------------------------------------------
# family search: q = (1, m, H-m-1, -H)
# --------------------------------------------------------------------------

def family_coprime(H, m):
    """Pairwise coprimality for (1, m, H-m-1, -H)."""
    n = H - m - 1
    if m < 1 or n < 1:
        return False
    return (gcd(m, H - 1) == 1 and
            gcd(m, H) == 1 and
            gcd(m + 1, H) == 1)


def search_family(Hmax, tau=None, limit=12):
    """Find examples of the family (1,m,H-m-1,-H).

    If tau is None, look for the GAP (outside Theorem 1.6 for all tau,
    inside (W) for some small tau).  Otherwise look for a fixed-tau
    separation.
    """
    found = []
    for H in range(16, Hmax + 1):
        L = log2_star(H)
        if L <= 1:
            continue
        if tau is None:
            lo = threshold_sup(H, D1)       # m must be >= lo
            hi = threshold_sup(H, D05)      # m must be < hi
            strict_hi = True
        else:
            lo = threshold(H, tau, D1)      # m must be > lo
            hi = threshold(H, tau, D05)     # m must be <= hi
            strict_hi = False
        # min pair sum is m+1 when m <= (H-1)/2
        m_lo = int(lo)              # m >= lo (or > lo for fixed tau)
        m_hi = int(hi) + 1          # generous; filtered below
        m_hi = min(m_hi, (H - 1) // 2)
        for m in range(max(1, m_lo - 1), m_hi + 1):
            if not family_coprime(H, m):
                continue
            q = (1, m, H - m - 1, -H)
            if min_pair_sum(q) != m + 1:
                continue
            mm = m + 1
            if tau is None:
                if not (lo <= mm):
                    continue
            else:
                if not (lo < mm):
                    continue
            if strict_hi:
                if not (mm < hi):
                    continue
            else:
                if not (mm <= hi):
                    continue
            found.append((H, m, q))
            if len(found) >= limit:
                return found
    return found


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def exhaustive_min_gap(B, tau=None):
    """Exhaustive search over |x_i| <= B for a separator.

    If tau is None, look for the GAP (outside T1.6 for every tau).
    Otherwise look for a fixed-tau separator.
    Returns the list sorted by (H, m, q), and the minimal H found.
    """
    found = []
    for x1 in range(-B, B + 1):
        for x2 in range(-B, B + 1):
            for x3 in range(-B, B + 1):
                x4 = -(x1 + x2 + x3)
                if x4 == 0 or abs(x4) > B:
                    continue
                q = (x1, x2, x3, x4)
                if not pairwise_coprime(q):
                    continue
                H = H_of(q)
                if H <= 15:
                    continue
                L = log2_star(H)
                if L <= 1:
                    continue
                if tau is None:
                    lo = threshold_sup(H, D1)
                    hi = threshold_sup(H, D05)
                    strict_hi = True
                else:
                    lo = threshold(H, tau, D1)
                    hi = threshold(H, tau, D05)
                    strict_hi = False
                m = min_pair_sum(q)
                if tau is None:
                    if not (lo <= m):
                        continue
                else:
                    if not (lo < m):
                        continue
                if strict_hi:
                    if not (m < hi):
                        continue
                else:
                    if not (m <= hi):
                        continue
                found.append((H, m, q))
    found.sort()
    return found


def main():
    print("=" * 78)
    print("(W) vs Theorem 1.6: explicit separators")
    print("=" * 78)
    print()

    # Example A: fixed tau = 1/2.  Satisfies (W)_{1/2}, fails T1.6_{1/2}.
    # (It *does* satisfy T1.6 for some smaller tau, since m < H/exp(L).)
    report((1, 3, 31, -35), D05,
           "A: fixed tau = 1/2 (does not separate the unions)")

    # Example B: in the GAP.  Satisfies (W) for tau = 0.02, and fails
    # Theorem 1.6 for EVERY tau > 0.  This is the smallest H for which
    # an admissible quadruple exists in the GAP (H = 25 > e^e); see
    # exhaustive search below.
    report((1, 7, 17, -25), Decimal("0.02"),
           "B: GAP, outside T1.6 for every tau (tau = 0.02 witness)")

    # A second, larger GAP example with a wide margin.
    report((1, 1501, 8497, -9999), Decimal("0.1"),
           "C: GAP, wider margin (tau = 0.1 witness)")

    # Example D: a *large* fixed-tau = 1/2 separator, showing that the gap
    # is not a small-H artifact.  Family: q = (1, m-1, w, -(m+w)) with
    # m = 10^6 and w = 4005*m + 1.
    report((1, 999999, 4005000001, -4006000001), D05,
           "D: large fixed tau = 1/2 example (H ~ 4*10^9)")

    # Exhaustive search for the minimal H.
    print("=" * 78)
    print("Exhaustive search over |x_i| <= 25 (covers every H <= 25)")
    print("=" * 78)
    ex = exhaustive_min_gap(25, tau=None)
    print(f"  GAP quadruples found: {len(ex)}")
    if ex:
        print(f"  minimal H = {ex[0][0]}, minimal m = {ex[0][1]}")
        print("  first few (up to relabelling/sign):")
        seen = set()
        for H, m, q in ex:
            key = tuple(sorted(abs(x) for x in q))
            if key in seen:
                continue
            seen.add(key)
            print(f"    H={H:3d}  q={q}  m={m}")
            if len(seen) >= 6:
                break
    print()

    # Further examples found in the family (1, m, H-m-1, -H).
    print("=" * 78)
    print("Family search  q = (1, m, H-m-1, -H)")
    print("=" * 78)
    print()

    fam_gap = search_family(5000, tau=None, limit=8)
    print(f"[GAP examples, H <= 5000, first {len(fam_gap)}]:")
    for H, m, q in fam_gap:
        L = log2_star(H)
        mm = min_pair_sum(q)
        print(f"  H={H:5d}  q={q}  m={mm:4d}  "
              f"H/e^L={threshold_sup(H,D1):.3f}  "
              f"H/e^sqrt(L)={threshold_sup(H,D05):.3f}  "
              f"L={L:.4f}")
    print()

    fam_tau = search_family(5000, tau=D05, limit=8)
    print(f"[fixed tau = 1/2 examples, H <= 5000, first {len(fam_tau)}]:")
    for H, m, q in fam_tau:
        mm = min_pair_sum(q)
        print(f"  H={H:5d}  q={q}  m={mm:4d}  "
              f"T1.6={threshold(H,D05,D1):.3f}  "
              f"(W)={threshold(H,D05,D05):.3f}")
    print()

    # Sanity check of the log* convention: direct truncation of log_k
    # equals iterated truncation log^*(log_{k-1}^*(t)).
    print("=" * 78)
    print("Sanity check: direct vs iterated truncation of log_k^*")
    print("=" * 78)

    def iterated(t, k):
        v = Decimal(t)
        for _ in range(k):
            if v <= 0:
                return D1
            v = v.ln()
            if v < 1:
                v = D1
        return v

    ok = True
    for t in [D1 + D05, Decimal(2), Decimal("15.1"), Decimal("15.2"),
              Decimal(100), Decimal("1e10"), Decimal("1e100"),
              Decimal("1e1000")]:
        for k in (1, 2, 3):
            a = log_star(t, k)
            b = iterated(t, k)
            if abs(a - b) > Decimal("1e-60"):
                ok = False
                print(f"  MISMATCH t={t} k={k}: direct={a} iterated={b}")
    print(f"  all checked values agree: {ok}")
    print()


if __name__ == "__main__":
    main()
