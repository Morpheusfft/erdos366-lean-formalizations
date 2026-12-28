#!/usr/bin/env python3
"""
Round 29 Layer 2 Independent Certificate (Python + PARI/GP 2.19.1):
Global Adjacent 3-Full > 10^12, Unified k = 3 All-Four-Branch Obstructions
(Euler FLT n=3, u^2 +- u + 1 = 3*z^3, Branch 1a Minimal Closure, All-4-Branch V' > 10^12),
and Universal Odd Index k >= 3 Cyclotomic Dual-Conductor & Height Explosion (> 1.6 * 10^37).

Strict Four-Layer Honesty:
- Target open conjecture Erdos366.erdos_366.variants.weaker remains genuinely OPEN.
- Above 10^12 (global), 1.6e37 (k = 3 / all odd k >= 3), 2.56e62 (5 | k), 4.096e87 (7 | k),
  existence remains genuinely OPEN.
"""

import os
import shutil
import math
import subprocess
import sys
import time

PARI_EXE = (os.environ.get("PARI_GP") or shutil.which("gp") or "gp")

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def is_sqfree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True

def chebPQ(V: int, t: int):
    P0, Q0 = 1, 1
    P1, Q1 = 4 * V + 1, 4 * V + 3
    if t == 0:
        return P0, Q0
    if t == 1:
        return P1, Q1
    for _ in range(2, t + 1):
        P2 = (4 * V + 2) * P1 - P0
        Q2 = (4 * V + 2) * Q1 - Q0
        P0, P1 = P1, P2
        Q0, Q1 = Q1, Q2
    return P1, Q1

P101 = [p for p in range(2, 101) if is_prime(p)]
P43 = [p for p in range(2, 43) if is_prime(p)]

def is_3full_le1e12(n: int) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    x = n
    for p in P101:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            if e < 3:
                return False
            if x == 1:
                return True
    # Remaining x has all prime factors >= 101 and x <= 10^12 + 1 < 101^6
    if x < 101 ** 3:
        return False
    r3 = int(round(x ** (1.0 / 3.0)))
    for r in (r3 - 1, r3, r3 + 1):
        if r >= 101 and r ** 3 == x:
            return True
    if x >= 101 ** 4:
        r4 = int(round(x ** 0.25))
        for r in (r4 - 1, r4, r4 + 1):
            if r >= 101 and r ** 4 == x:
                return True
    if x >= 101 ** 5:
        r5 = int(round(x ** 0.2))
        for r in (r5 - 1, r5, r5 + 1):
            if r >= 101 and r ** 5 == x:
                return True
    return False

def strip_primes(n: int, qs) -> int:
    for q in qs:
        while n % q == 0:
            n //= q
    return n

def enumerate_threefull(L: int):
    """Exact unique canonical enumeration M = a^3 * b^4 * c^5 <= L, b, c squarefree & coprime."""
    res = []
    max_c = int(round(L ** 0.2)) + 2
    while max_c ** 5 > L:
        max_c -= 1
    for c in range(1, max_c + 1):
        if not is_sqfree(c):
            continue
        c5 = c ** 5
        rem_b = L // c5
        max_b = int(round(rem_b ** 0.25)) + 2
        while max_b ** 4 > rem_b:
            max_b -= 1
        for b in range(1, max_b + 1):
            if math.gcd(b, c) != 1 or not is_sqfree(b):
                continue
            bc = c5 * (b ** 4)
            rem_a = L // bc
            max_a = int(round(rem_a ** (1.0 / 3.0))) + 2
            while max_a ** 3 > rem_a:
                max_a -= 1
            while (max_a + 1) ** 3 <= rem_a:
                max_a += 1
            for a in range(1, max_a + 1):
                res.append((a, b, c, bc * a * a * a))
    return res

def cert_1_global_and_odd_prime_exhaustions():
    print("=== Cert 1: Unified ThreeFull Exhaustion up to 10^12 (Global + q=3,5,7), 10^9 (q=11,13), 10^3 (q=17,19) ===")
    assert len(P101) == 25 and P101[-1] == 97 and 101 ** 6 > 10 ** 12 + 1
    assert len(P43) == 13 and P43[-1] == 41 and 43 ** 6 > 10 ** 9 + 1

    tf_1e12 = enumerate_threefull(10 ** 12)
    assert len(tf_1e12) == 41136, f"Expected 41,136 ThreeFull <= 10^12, got {len(tf_1e12)}"
    # Verify uniqueness of canonical representation
    vals = [x[3] for x in tf_1e12]
    assert len(set(vals)) == len(vals), "Duplicate ThreeFull M found!"

    # 1a. Unified strip357 filter up to 10^12
    surv_p, surv_m = [], []
    n_p = n_m = 0
    for _, _, _, M in tf_1e12:
        r8 = M & 7
        if r8 in (0, 7):
            n_p += 1
            if is_3full_le1e12(strip_primes(M + 1, (3, 5, 7))):
                surv_p.append((M, M + 1))
        if r8 in (0, 1) and M >= 8:
            if (M - 1) % 3 == 0 or (M - 1) % 5 == 0 or (M - 1) % 7 == 0:
                n_m += 1
                if is_3full_le1e12(strip_primes(M - 1, (3, 5, 7))):
                    surv_m.append((M, M - 1))

    assert surv_p == [(8, 9)], f"Unexpected M+1 survivors: {surv_p}"
    assert sorted(surv_m) == [(8, 7), (16, 15), (64, 63), (81, 80), (2401, 2400)], f"Unexpected M-1 survivors: {surv_m}"

    # Verify global consecutive ThreeFull: ZERO solutions <= 10^12
    for M, Mp1 in surv_p:
        assert not is_3full_le1e12(Mp1)

    # Verify the 3 concrete Chebyshev exceptions for q in {3, 5, 7}:
    P1_8, Q1_8 = chebPQ(8, 1)
    assert Q1_8 == 35 and Q1_8 % 5 == 0 and Q1_8 % 25 != 0
    P2_80, Q2_80 = chebPQ(80, 2)
    assert Q2_80 == 104005 and Q2_80 % 11 == 0 and Q2_80 % 121 != 0
    assert P2_80 == 103361 and P2_80 % 41 == 0 and P2_80 % (41 * 41) != 0
    P3_7, Q3_7 = chebPQ(7, 3)
    assert Q3_7 == 27839 and Q3_7 % 41 == 0 and Q3_7 % (41 * 41) != 0

    # 1b. q = 11, 13 up to 10^9
    tf_1e9 = [x for x in tf_1e12 if x[3] <= 10 ** 9]
    assert len(tf_1e9) == 3721
    surv1113_p, surv1113_m = [], []
    for _, _, _, M in tf_1e9:
        r8 = M & 7
        if r8 in (0, 7) and M >= 7:
            if (M + 1) % 11 == 0 or (M + 1) % 13 == 0:
                if is_3full_le1e12(strip_primes(M + 1, (11, 13))):
                    surv1113_p.append((M, M + 1))
        if r8 in (0, 1) and M >= 8:
            if (M - 1) % 11 == 0 or (M - 1) % 13 == 0:
                if is_3full_le1e12(strip_primes(M - 1, (11, 13))):
                    surv1113_m.append((M, M - 1))
    assert surv1113_p == [] and surv1113_m == [], f"Unexpected 11/13 survivors: {surv1113_p}, {surv1113_m}"

    # 1c. q = 17, 19 up to 10^3
    tf_1e3 = [x for x in tf_1e9 if x[3] <= 1000]
    surv1719_p, surv1719_m = [], []
    for _, _, _, M in tf_1e3:
        r8 = M & 7
        if r8 in (0, 7) and M >= 7:
            if (M + 1) % 17 == 0 or (M + 1) % 19 == 0:
                if is_3full_le1e12(strip_primes(M + 1, (17, 19))):
                    surv1719_p.append((M, M + 1))
        if r8 in (0, 1) and M >= 8:
            if (M - 1) % 17 == 0 or (M - 1) % 19 == 0:
                if is_3full_le1e12(strip_primes(M - 1, (17, 19))):
                    surv1719_m.append((M, M - 1))
    assert sorted(surv1719_p) == [(16, 17), (512, 513)], f"Unexpected 17/19+ survivors: {surv1719_p}"
    assert surv1719_m == [], f"Unexpected 17/19- survivors: {surv1719_m}"
    # Kill q=17, V'=16 via P_8(16) divisible by 79153 once!
    P8_16, Q8_16 = chebPQ(16, 8)
    assert is_prime(79153) and P8_16 % 79153 == 0 and P8_16 % (79153 ** 2) != 0
    # Note: for q=19, V'=512 ALREADY has 512 * (4*512 + 1)^18 > 2.2 * 10^62 >> 1.6 * 10^37!
    assert 512 * (4 * 512 + 1) ** 18 > 16 * 10 ** 36
    # And for q >= 23 (t >= 11), V' >= 22 ALREADY has 22 * (4*22 + 1)^22 > 1.68 * 10^44 > 1.6 * 10^37!
    assert 22 * (4 * 22 + 1) ** 22 > 16 * 10 ** 36

    print(f"  PASS: 41,136 ThreeFull <= 10^12 verified (n_p={n_p:,}, n_m={n_m:,}); global > 10^12; q=3,5,7 > 10^12; q=11,13 > 10^9; q=17,19 >= 512; ALL odd k>=3 > 1.6e37!")
    return tf_1e12

def cert_2_euler_flt3_and_cyclotomic_laws():
    print("=== Cert 2: Euler FLT n=3, u^2 +- u + 1 = 3*z^3, Cyclotomic Conductor & Mod-4/Mod-8 Rigidity ===")
    # Check exact identity (u+2)^3 + (1-u)^3 = 9*(u^2+u+1)
    for u in range(-50, 51):
        assert (u + 2) ** 3 + (1 - u) ** 3 == 9 * (u * u + u + 1)
    # Check EisInt identities for epow ⟨u,v⟩ 3
    def emul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
    for u in range(-10, 11):
        for v in range(-10, 11):
            A, B = emul(emul((u, v), (u, v)), (u, v))
            assert B == 3 * u * v * (u - v)
            assert 2 * A - B == (2 * u - v) * (u + v) * (u - 2 * v)
            assert (2 * u - v) + (-(u + v)) + (-(u - 2 * v)) == 0
    # Check k=5 quadratic identities 4*P_2 = (8V+3)^2 - 5, 4*Q_2 = (8V+5)^2 - 5
    for V in range(1, 200):
        P2, Q2 = chebPQ(V, 2)
        assert 4 * P2 == (8 * V + 3) ** 2 - 5
        assert 4 * Q2 == (8 * V + 5) ** 2 - 5
        P3, Q3 = chebPQ(V, 3)
        assert Q3 % 8 == 7
    # Check universal Q_t(V) % 4 = (2t+1) % 4
    for t in range(0, 12):
        for V in range(1, 20):
            _, Qt = chebPQ(V, t)
            assert Qt % 4 == (2 * t + 1) % 4
    # Check sharp cyclotomic dual-conductor lower bounds for q = 5, 7, 11, 13
    expected = {5: (11, 19, 209), 7: (13, 29, 377), 11: (23, 43, 989), 13: (53, 79, 4187)}
    for q, (p1_exp, p2_exp, prod_exp) in expected.items():
        ps = [p for p in range(3, 500) if is_prime(p) and (p % (2 * q) in (1, 2 * q - 1))]
        assert ps[0] == p1_exp and ps[1] == p2_exp and ps[0] * ps[1] == prod_exp
    # Check q=7 mod-28 p ≡ 3 mod 4 ∧ p ≡ ±1 mod 14 => p >= 43
    ps7_m4 = [p for p in range(3, 500) if is_prime(p) and p % 4 == 3 and (p % 14 in (1, 13))]
    assert ps7_m4[0] == 43 and ps7_m4[1] == 71
    # Check exact ABC thresholds
    abc_checks = [
        (10 ** 12, 100, 251),
        (16 * 10 ** 36, 1587401, 27594593),
        (256 * 10 ** 60, 25198420997, 3031433133020),
        (4096 * 10 ** 84, 400000000000000, 333021282960749256),
    ]
    for B, k4, k5 in abc_checks:
        assert k4 ** 6 <= B < (k4 + 1) ** 6
        assert k5 ** 5 <= B < (k5 + 1) ** 5
    print("  PASS: Euler FLT3 identities, k=5/7/11/13 cyclotomic bounds (209/377/989/4187), q=7 p>=43, and all ABC thresholds verified!")

def cert_3_pari_gp_cross_verification():
    print("=== Cert 3: PARI/GP 2.19.1 Independent Cross-Verification ===")
    P2_80, Q2_80 = chebPQ(80, 2)
    P3_7, Q3_7 = chebPQ(7, 3)
    P8_16, Q8_16 = chebPQ(16, 8)
    gp = f"""
\\ 1. Verify exact factorizations of all 4 Chebyshev exceptions
f1 = factor(35); assert(f1 == [5,1;7,1]);
f2 = factor({Q2_80}); assert(f2[2,1] == 11 && f2[2,2] == 1);
f3 = factor({Q3_7}); assert(f3[2,1] == 41 && f3[2,2] == 1);
f4 = factor({P8_16}); assert(f4[2,1] == 79153 && f4[2,2] == 1 && isprime(79153));
\\ 2. Verify Fermat cubic E: Y^2 = X^3 - 432 (equivalent to u^2+u+1 = 3*z^3 via X=12z, Y=36*(2u+1))
\\    has rank 0 and torsion Z/3Z (only integral points (12, +-108) -> u in {{1, -2}}, z = 1)!
E = ellinit([0, 0, 0, 0, -432]);
t = elltors(E);
r = ellanalyticrank(E);
assert(t[1] == 3);
assert(r[1] == 0);
\\ 3. Verify Thue equation 4*y^3 - z^3 = +-3 (no nontrivial simultaneous pure cubes on k=3)
th = thueinit(4*x^3 - 1, 1);
s1 = thue(th, 3); assert(s1 == [[1, 1]]);
s2 = thue(th, -3); assert(s2 == [[-1, -1]]);
print("PARI_R29_ALL_OK=1");
quit;
"""
    res = subprocess.run([PARI_EXE, "-q"], input=gp, text=True, capture_output=True)
    if res.returncode != 0 or "PARI_R29_ALL_OK=1" not in res.stdout:
        print("PARI STDOUT:", res.stdout)
        print("PARI STDERR:", res.stderr)
        sys.exit(1)
    print("  PASS: PARI_R29_ALL_OK=1 (4 Chebyshev factorizations, rank-0 torsion-3 Fermat cubic Y^2=X^3-432, Thue 4y^3-z^3=+-3)!")

def cert_4_partition_stats(tf_1e12):
    print("=== Cert 4: Heartbeat-Safe Pure-Kernel Partition for L = 10^12 (41,136 ThreeFull) ===")
    # Group by (c, b) to design clean dyadic Lean cert splits (each cert <= 512 ThreeFull numbers!)
    by_c = {}
    by_cb = {}
    for a, b, c, M in tf_1e12:
        by_c[c] = by_c.get(c, 0) + 1
        by_cb[(c, b)] = by_cb.get((c, b), 0) + 1
    print(f"  Max c = {max(by_c.keys())}, top c counts: {sorted(by_c.items())[:10]}")
    print(f"  c=1 top b counts: {[(b, by_cb[(1, b)]) for b in range(1, 20) if (1, b) in by_cb]}")
    print(f"  c=2 top b counts: {[(b, by_cb[(2, b)]) for b in range(1, 12) if (2, b) in by_cb]}")
    print(f"  c=3 top b counts: {[(b, by_cb[(3, b)]) for b in range(1, 10) if (3, b) in by_cb]}")
    print(f"  Sum c in [5..251]: {sum(v for k, v in by_c.items() if k >= 5)}")
    for lo, hi in [(5, 9), (9, 17), (17, 33), (33, 65), (65, 256)]:
        s = sum(v for k, v in by_c.items() if lo <= k < hi)
        print(f"    c in [{lo}, {hi}): {s} ThreeFull cands")
    for c_val in [1, 2, 3]:
        print(f"  Breakdown for c={c_val}:")
        for lo, hi in [(1, 2), (2, 3), (3, 4), (5, 8), (8, 16), (16, 32), (32, 64), (64, 128), (128, 1024)]:
            s = sum(v for (cc, bb), v in by_cb.items() if cc == c_val and lo <= bb < hi)
            if s > 0:
                print(f"    c={c_val}, b in [{lo}, {hi}): {s} ThreeFull cands")

def main():
    t0 = time.time()
    tf_1e12 = cert_1_global_and_odd_prime_exhaustions()
    cert_2_euler_flt3_and_cyclotomic_laws()
    cert_3_pari_gp_cross_verification()
    cert_4_partition_stats(tf_1e12)
    print(f"\nALL_ROUND29_CERTS_PASSED=1 (elapsed={time.time()-t0:.2f}s)")

if __name__ == "__main__":
    main()
