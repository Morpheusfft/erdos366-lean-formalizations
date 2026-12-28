#!/usr/bin/env python3
"""
Round 31 (Route A) — Layer 2 Independent Python 3 + PARI/GP 2.19.1 Verification Certificate
for Small-Core k = 1 Windows a0', b0' in {17, 19, 21, 22, 23} and Residual Pell Core a0', b0' >= 26, a0'*b0' >= 754.

Independently verifies:
  1. PARI/GP 2.19.1 class numbers & class group structures of Q(sqrt(-d)) for d in {17, 19, 21, 22, 23}:
       h(-68) = 4 (C_4), h(-19) = 1 (Heegner UFD), h(-84) = 4 (C_2 x C_2), h(-88) = 2 (C_2), h(-23) = 3 (C_3).
  2. All ideal-free algebraic divisibility identities for h = 4 (d = 17, 21) and h = 3 (d = 23).
  3. Exact mod-9 cube residue classes for Z[sqrt(-17)], Z[sqrt(-21)] (only 2 unit classes!), Z[sqrt(-22)],
     and Z[(1 + sqrt(-19))/2].
  4. All 96 all-height prime-power annihilations across all 5 cores (12 + 24 + 13 + 17 + 30 = 96):
       - Z[sqrt(-17)] (h=4, C_4): 6 p*y^3 + 6 p^2*y^3 = 12 families (+ pure cube ne y^3)
       - Z[(1+sqrt(-19))/2] (h=1, UFD): 14 p*y^3 + 10 p^2*y^3 = 24 families (+ pure cube ne y^3)
       - Z[sqrt(-21)] (h=4, C_2 x C_2): 7 p*y^3 + 6 p^2*y^3 = 13 families (+ pure cube ne y^3)
       - Z[sqrt(-22)] (h=2, C_2, ALL X even & odd): 10 p*y^3 + 7 p^2*y^3 = 17 families (+ pure cube ne y^3)
       - Z[(1+sqrt(-23))/2] (h=3, C_3, FIRST-EVER class-number-3 engine!):
           * 16 even-X non-principal families (p in {3,13,29,31,41,47,71,73}, r in {1,2})
           * 14 odd-X families (y^3, 16*y^3, and 12 principal families p in {59,101,167,173,211,223}, r in {1,2})
  5. Complete exhaustion of ALL 49,051 candidates (31,718 unique X <= 10^8 with ThreeFull(D*X^2))
     across D in {17, 19, 21, 22, 23} and both signs D*X^2 +/- 1, proving ZERO adjacent 3-full solutions
     (hence X > 10^8 and n > D * 10^16 unconditionally, ZERO hmin).
  6. Exact ABC explicit multiplier thresholds K4, K5 for 17..23 * 10^16 and exact residual core bound
     a0', b0' >= 26, a0' * b0' >= 754 (26 * 29 = 754).
"""

import os
import shutil
import math
import subprocess
import time

GP_PATH = (os.environ.get("PARI_GP") or shutil.which("gp") or "gp")


def primes_up_to(n: int):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def is_sf(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def zdmul(d, x, y):
    return (x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def zdpow(d, x, r):
    res = (1, 0)
    for _ in range(r):
        res = zdmul(d, res, x)
    return res


def wcmul(c, x, y):
    return (x[0] * y[0] - c * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def wcpow(c, x, r):
    res = (1, 0)
    for _ in range(r):
        res = wcmul(c, res, x)
    return res


def verify_pari_number_fields():
    gp_code = r"""{
expected = [[17, -68, 4, [4]], [19, -19, 1, []], [21, -84, 4, [2, 2]], [22, -88, 2, [2]], [23, -23, 3, [3]]];
for(i = 1, 5,
  e = expected[i];
  D = e[1];
  K = bnfinit(x^2 + D);
  if(K.disc != e[2] || K.clgp.no != e[3] || K.clgp.cyc != e[4],
    error("Mismatch for D=", D);
  );
);
/* Verify D=23 Thue equation for even-X non-principal class has 0 solutions */
T23 = thueinit(3*x^3 + 69*x^2 - 207*x - 529, 1);
if(#thue(T23, 128) != 0 || #thue(T23, -128) != 0, error("Unexpected D=23 Thue solution"));
/* Verify rank-0 elliptic curves E17+ and E22+ */
E17p = ellinit([0, 0, 0, 0, -17^3]);
E22p = ellinit([0, 0, 0, 0, -22^3]);
if(ellanalyticrank(E17p)[1] != 0 || elltors(E17p)[1] != 2, error("E17+ mismatch"));
if(ellanalyticrank(E22p)[1] != 0 || elltors(E22p)[1] != 2, error("E22+ mismatch"));
print("PARI_R31_ALL_OK=1");
}
quit;
"""
    res = subprocess.run([GP_PATH, "-q", "-f"], input=gp_code, capture_output=True, text=True, check=True)
    assert "PARI_R31_ALL_OK=1" in res.stdout, f"PARI failed: {res.stdout}\n{res.stderr}"
    print("PARI_R31_ALL_OK=1")


def verify_ideal_free_divisibility():
    # d=17, k=3: 3 | a + s*b => 9 | (1 + s*sqrt(-17)) * (a + b*sqrt(-17))^2
    for s in (1, -1):
        for a in range(9):
            for b in range(9):
                if (a + s * b) % 3 == 0:
                    pr = zdmul(17, (1, s), zdmul(17, (a, b), (a, b)))
                    assert pr[0] % 9 == 0 and pr[1] % 9 == 0
    # d=17, p=3: N(8 +/- sqrt(-17)) = 81 = 3^4
    assert 8 * 8 + 17 * 1 == 81
    # d=21, k=3: 3 | a => 3 | (a + b*sqrt(-21))^2
    for a in range(9):
        for b in range(9):
            if a % 3 == 0:
                pr = zdmul(21, (a, b), (a, b))
                assert pr[0] % 3 == 0 and pr[1] % 3 == 0
    # d=21, k=5: 5 | a + 2*s*b => 25 | (2 + s*sqrt(-21)) * (a + b*sqrt(-21))^2
    for s in (1, -1):
        for a in range(25):
            for b in range(25):
                if (a + 2 * s * b) % 5 == 0:
                    pr = zdmul(21, (2, s), zdmul(21, (a, b), (a, b)))
                    assert pr[0] % 25 == 0 and pr[1] % 25 == 0
    # d=21, p=5: N(-17 +/- 4*sqrt(-21)) = 625 = 5^4
    assert (-17) ** 2 + 21 * (4 ** 2) == 625
    # d=23 (c=6), k=3: 3 | a => 27 | (1, 2)*pi^3; 3 | a+b => 27 | (-3, 2)*pi^3
    for a in range(27):
        for b in range(27):
            if a % 3 == 0:
                pr = wcmul(6, (1, 2), wcpow(6, (a, b), 3))
                assert pr[0] % 27 == 0 and pr[1] % 27 == 0
            if (a + b) % 3 == 0:
                pr = wcmul(6, (-3, 2), wcpow(6, (a, b), 3))
                assert pr[0] % 27 == 0 and pr[1] % 27 == 0
    # d=23 (c=6), p=2: N(2, -1) = N(1, 1) = 8; p=3: N(1, 2) = N(-3, 2) = 27
    assert 2 * 2 + 2 * (-1) + 6 * 1 == 8
    assert 1 * 1 + 1 * 1 + 6 * 1 == 8
    assert 1 * 1 + 1 * 2 + 6 * 4 == 27
    assert (-3) ** 2 + (-3) * 2 + 6 * 4 == 27
    print("IDEAL_FREE_IDENTITIES_OK=1")


def verify_local_annihilations():
    # Exact mod-9 cube sets
    c9_17 = sorted(set((zdpow(17, (a, b), 3)[0] % 9, zdpow(17, (a, b), 3)[1] % 9)
                       for a in range(9) for b in range(9)))
    c9_21 = sorted(set((zdpow(21, (a, b), 3)[0] % 9, zdpow(21, (a, b), 3)[1] % 9)
                       for a in range(9) for b in range(9) if (a * a + 21 * b * b) % 3 != 0))
    c9_22 = sorted(set((zdpow(22, (a, b), 3)[0] % 9, zdpow(22, (a, b), 3)[1] % 9)
                       for a in range(9) for b in range(9) if (a * a + 22 * b * b) % 3 != 0))
    c9_19 = sorted(set((wcpow(5, (a, b), 3)[0] % 9, wcpow(5, (a, b), 3)[1] % 9)
                       for a in range(9) for b in range(9) if (a * a + a * b + 5 * b * b) % 3 != 0))
    assert c9_17 == [(0, 0), (0, 1), (0, 8), (1, 0), (4, 4), (4, 5), (5, 4), (5, 5), (8, 0)]
    assert c9_21 == [(1, 0), (8, 0)]
    assert c9_22 == [(0, 4), (0, 5), (1, 0), (2, 1), (2, 8), (7, 1), (7, 8), (8, 0)]
    assert c9_19 == [(0, 4), (0, 5), (1, 0), (1, 7), (4, 5), (5, 4), (8, 0), (8, 2)]

    def assert_zd_blocked(d, c9, p, r, rep):
        assert is_prime(p) and p % 2 == 1
        assert rep[0] ** 2 + d * rep[1] ** 2 == p
        B = int(math.isqrt(p))
        reps = []
        for b in range(-B, B + 1):
            rem = p - d * b * b
            if rem < 0:
                continue
            a = int(math.isqrt(rem))
            if a * a == rem:
                reps.append((a, b))
                if a != 0:
                    reps.append((-a, b))
        assert reps
        for pa, pb in reps:
            mu = zdpow(d, (pa, pb), r)
            blk9 = all(zdmul(d, mu, g)[0] % 9 != 1 for g in c9)
            blk_rec = False
            if p % 3 == 1 and pb % p != 0:
                sMod = (pa * pow(pb % p, p - 2, p)) % p
                val = (mu[0] + mu[1] * sMod) % p
                if val != 0:
                    invV = pow(val, p - 2, p)
                    if pow((2 * invV) % p, (p - 1) // 3, p) != 1:
                        blk_rec = True
            assert blk9 or blk_rec, f"Not blocked: d={d}, p={p}, r={r}, rep={(pa, pb)}"

    def assert_wc19_blocked(p, r, rep):
        assert is_prime(p) and p % 2 == 1
        assert rep[0] ** 2 + rep[0] * rep[1] + 5 * rep[1] ** 2 == p
        Bb = int(math.isqrt(4 * p // 19)) + 1
        reps = []
        for b in range(-Bb, Bb + 1):
            rem = 4 * p - 19 * b * b
            if rem < 0:
                continue
            u = int(math.isqrt(rem))
            if u * u == rem:
                for sgn in (u, -u):
                    if (sgn - b) % 2 == 0:
                        reps.append(((sgn - b) // 2, b))
        reps = sorted(set(reps))
        assert reps
        for pa, pb in reps:
            mu = wcpow(5, (pa, pb), r)
            blk9 = all((2 * wcmul(5, mu, g)[0] + wcmul(5, mu, g)[1]) % 9 != 2 for g in c9_19)
            blk_rec = False
            if p % 3 == 1 and pb % p != 0:
                invB = pow(pb % p, p - 2, p)
                wMod = ((pa + pb) * invB) % p
                val = (mu[0] + mu[1] * wMod) % p
                if val != 0:
                    invV = pow(val, p - 2, p)
                    if pow((2 * invV) % p, (p - 1) // 3, p) != 1:
                        blk_rec = True
            assert blk9 or blk_rec, f"Not blocked: d=19, p={p}, r={r}, rep={(pa, pb)}"

    def assert_wc6_no_prim_rep(M):
        B = int(math.isqrt(4 * M // 23)) + 1
        for bn in range(B + 1):
            rem = 4 * M - 23 * bn * bn
            if rem < 0:
                continue
            u = math.isqrt(rem)
            if u * u == rem and (u % 2) == (bn % 2):
                a1 = (u + bn) // 2
                a2 = abs(u - bn) // 2
                assert math.gcd(a1, bn) != 1 and math.gcd(a2, bn) != 1, f"Found prim rep for M={M}: bn={bn}, u={u}"

    z17_r1 = [(157, (2, 3)), (293, (15, 2)), (349, (14, 3)), (353, (9, 4)), (409, (16, 3)), (509, (21, 2))]
    z17_r2 = [(149, (9, 2)), (281, (3, 4)), (349, (14, 3)), (461, (6, 5)), (569, (12, 5)), (613, (1, 6))]
    for p, rep in z17_r1:
        assert_zd_blocked(17, c9_17, p, 1, rep)
    for p, rep in z17_r2:
        assert_zd_blocked(17, c9_17, p, 2, rep)

    w19_r1 = [(5, (-1, 1)), (7, (-2, 1)), (11, (-3, 1)), (43, (-2, 3)), (47, (-7, 1)), (61, (-8, 1)),
              (73, (-7, 3)), (101, (-7, 4)), (137, (-12, 1)), (139, (-7, 5)), (157, (-11, 4)),
              (163, (-13, 2)), (191, (-11, 5)), (199, (-14, 3))]
    w19_r2 = [(23, (-3, 2)), (61, (-8, 1)), (83, (-9, 2)), (131, (-6, 5)), (139, (-7, 5)),
              (149, (-8, 5)), (157, (-11, 4)), (199, (-14, 3)), (229, (-13, 5)), (239, (-6, 7))]
    for p, rep in w19_r1:
        assert_wc19_blocked(p, 1, rep)
    for p, rep in w19_r2:
        assert_wc19_blocked(p, 2, rep)

    z21_r1 = [(37, (4, 1)), (109, (5, 2)), (193, (2, 3)), (277, (16, 1)), (421, (20, 1)), (457, (11, 4)), (541, (4, 5))]
    z21_r2 = [(37, (4, 1)), (109, (5, 2)), (193, (2, 3)), (337, (1, 4)), (373, (17, 2)), (541, (4, 5))]
    for p, rep in z21_r1:
        assert_zd_blocked(21, c9_21, p, 1, rep)
    for p, rep in z21_r2:
        assert_zd_blocked(21, c9_21, p, 2, rep)

    z22_r1 = [(31, (3, 1)), (47, (5, 1)), (97, (3, 2)), (103, (9, 1)), (113, (5, 2)),
              (137, (7, 2)), (191, (13, 1)), (223, (5, 3)), (257, (13, 2)), (313, (15, 2))]
    z22_r2 = [(23, (1, 1)), (31, (3, 1)), (103, (9, 1)), (199, (1, 3)), (223, (5, 3)), (311, (17, 1)), (313, (15, 2))]
    for p, rep in z22_r1:
        assert_zd_blocked(22, c9_22, p, 1, rep)
    for p, rep in z22_r2:
        assert_zd_blocked(22, c9_22, p, 2, rep)

    # D=23 (h=3): 16 even-X non-principal families + 2 odd-X (y^3, 16*y^3) + 12 odd-X principal families = 30!
    c23_even_p = [3, 13, 29, 31, 41, 47, 71, 73]
    for p in c23_even_p:
        assert is_prime(p)
        assert_wc6_no_prim_rep(p)
        assert_wc6_no_prim_rep(p * p)
    assert_wc6_no_prim_rep(2)   # 23*X^2 + 1 != y^3 (odd X)
    assert_wc6_no_prim_rep(4)   # 23*X^2 + 1 != 16*y^3 (odd X)
    c23_odd_p = [59, 101, 167, 173, 211, 223]
    for p in c23_odd_p:
        assert is_prime(p)
        assert_wc6_no_prim_rep(2 * p)
        assert_wc6_no_prim_rep(2 * p * p)

    total = len(z17_r1) + len(z17_r2) + len(w19_r1) + len(w19_r2) + len(z21_r1) + len(z21_r2) + len(z22_r1) + len(z22_r2) + 2 * len(c23_even_p) + 2 + 2 * len(c23_odd_p)
    assert total == 96
    print(f"LOCAL_ANNIHILATIONS_OK=96 (17:12, 19:24, 21:13, 22:17, 23:30)")


def verify_exhaustion_and_abc():
    P787 = primes_up_to(787)
    assert len(P787) == 138 and 797 ** 6 > 23 * 10 ** 16 + 1

    def is_exact_pow(n, k):
        r = int(round(n ** (1.0 / k)))
        for d in (r - 1, r, r + 1):
            if d > 0 and d ** k == n:
                return True
        return False

    def not_3full_23e16(m):
        if m <= 1:
            return True
        for p in P787:
            if m % p == 0:
                e = 0
                while m % p == 0:
                    m //= p
                    e += 1
                if e < 3:
                    return True
                if m == 1:
                    return False
        if m == 1:
            return False
        if m < 797 ** 3:
            return True
        return not (is_exact_pow(m, 3) or is_exact_pow(m, 4) or is_exact_pow(m, 5))

    LIM = 10 ** 8
    MAXM = LIM // 17
    twofull = set()
    for b in range(1, int(MAXM ** (1 / 3)) + 2):
        b3 = b ** 3
        if b3 > MAXM:
            break
        if not is_sf(b):
            continue
        for a in range(1, int((MAXM // b3) ** 0.5) + 2):
            m = a * a * b3
            if m > MAXM:
                break
            twofull.add(m)
    twofull = sorted(twofull)

    prime_factors = {17: [17], 19: [19], 21: [3, 7], 22: [2, 11], 23: [23]}
    total_unique_x = 0
    total_mod8_cands = 0
    for D in [17, 19, 21, 22, 23]:
        divs = [1]
        for p in prime_factors[D]:
            divs = divs + [d * p for d in divs]
        xs = set()
        for dsf in divs:
            mult = D * dsf
            lim_m = LIM // mult
            for m in twofull:
                if m > lim_m:
                    break
                xs.add(mult * m)
        xs = sorted(xs)
        total_unique_x += len(xs)
        for sgn in (1, -1):
            for x in xs:
                v = D * x * x + sgn
                if v % 2 == 0 and v % 8 != 0:
                    continue
                total_mod8_cands += 1
                assert not_3full_23e16(v), f"Unexpected 3-full hit: D={D}, x={x}, sgn={sgn}, v={v}"

    assert total_unique_x == 31718 and total_mod8_cands == 49051
    print(f"EXHAUSTION_1E8_OK=1 (unique_X={total_unique_x}, mod8_cands={total_mod8_cands}, hits=0)")

    # Exact ABC thresholds
    expected_abc = {
        17: (744, 2793),
        19: (758, 2855),
        21: (770, 2913),
        22: (776, 2940),
        23: (782, 2967),
    }
    for D, (k4, k5) in expected_abc.items():
        M = D * 10 ** 16 + 1
        assert k4 ** 6 <= M < (k4 + 1) ** 6
        assert k5 ** 5 <= M < (k5 + 1) ** 5

    # Exact residual squarefree Pell core bound
    sf_ge_26 = [x for x in range(1, 50) if is_sf(x) and x not in {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23}]
    assert sf_ge_26[0] == 26 and sf_ge_26[1] == 29
    min_prod = min(a * b for a in sf_ge_26 for b in sf_ge_26 if math.gcd(a, b) == 1)
    assert min_prod == 26 * 29 == 754
    print(f"ABC_AND_RESIDUAL_CORE_OK=1 (min_core=26, min_prod=754)")


if __name__ == "__main__":
    t0 = time.time()
    verify_pari_number_fields()
    verify_ideal_free_divisibility()
    verify_local_annihilations()
    verify_exhaustion_and_abc()
    print(f"ALL_ROUND31_CERTS_PASSED=1 (elapsed={time.time() - t0:.2f}s)")
