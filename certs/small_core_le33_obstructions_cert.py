import shutil
import os
"""
Round 32 (Route A): Independent Layer-2 Verification Certificate
Small-Core k = 1 Windows a0', b0' in {26, 29, 30, 31, 33} & Residual Pell Core >= 34, a0'*b0' >= 1190.
Verifies:
  1. PARI/GP 2.19.1 exact class groups: Cl(Q(sqrt(-26))) = C_6, Cl(Q(sqrt(-29))) = C_6,
     Cl(Q(sqrt(-30))) = C_2 x C_2, Cl(Q(sqrt(-31))) = C_3, Cl(Q(sqrt(-33))) = C_2 x C_2.
  2. Ideal-free algebraic division identities for C_6 (D=26, 29), C_2 x C_2 (D=30, 33), and C_3 (D=31, c=8).
  3. All 119 all-height infinite family annihilations (26:22, 29:22, 30:16, 31:38, 33:21).
  4. Complete X <= 10^8 exhaustion across all 5 windows (145 certified primes <= 829, 839^6 > 33e16+1).
  5. Exact explicit ABC(1/4), ABC(1/5) bounds and residual canonical squarefree Pell core >= 34, prod >= 1190.
"""
import math, subprocess, sys, time

GP_EXE = (os.environ.get("PARI_GP") or shutil.which("gp") or "gp")

def is_prime(n):
    if n < 2:
        return False
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return False
    return True

def zmul(d, x, y):
    return (x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def zpow3(d, x):
    return zmul(d, x, zmul(d, x, x))

def wmul(c, x, y):
    return (x[0] * y[0] - c * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

def wpow3(c, x):
    return wmul(c, x, wmul(c, x, x))

def verify_pari_class_groups():
    gp_code = r'''
{
  expected = [[26, -104, [6]], [29, -116, [6]], [30, -120, [2, 2]], [31, -31, [3]], [33, -132, [2, 2]]];
  for(i=1, #expected,
    d = expected[i][1]; disc = expected[i][2]; cyc = expected[i][3];
    K = bnfinit(x^2 + d);
    if(K.disc != disc || K.cyc != cyc,
      print("MISMATCH D=", d, " got ", K.disc, " ", K.cyc);
      quit(1);
    );
  );
  print("PARI_R32_ALL_OK=1");
}
'''
    res = subprocess.run([GP_EXE, '-q', '-f'], input=gp_code, capture_output=True, text=True)
    assert res.returncode == 0 and 'PARI_R32_ALL_OK=1' in res.stdout, f"PARI failed: {res.stdout}\n{res.stderr}"
    print("PARI_R32_ALL_OK=1")

def verify_ideal_free_identities():
    # C_6 (D=26): k=3 div27 (N(1+-sqrt(-26))=27), k=5 div125 (N(4-+3*sqrt(-26))=250)
    for s in (1, -1):
        for a in range(27):
            for b in range(27):
                if (a + s * b) % 3 == 0:
                    pr = zmul(26, (1, s), zpow3(26, (a, b)))
                    assert pr[0] % 27 == 0 and pr[1] % 27 == 0
        for a in range(25):
            for b in range(25):
                if (a + 2 * s * b) % 5 == 0:
                    pr = zmul(26, (4, -3 * s), zpow3(26, (a, b)))
                    assert pr[0] % 125 == 0 and pr[1] % 125 == 0
    # C_6 (D=29): k=3 div27 (N(5-+sqrt(-29))=54), k=5 div125 (N(3-+2*sqrt(-29))=125)
    for s in (1, -1):
        for a in range(27):
            for b in range(27):
                if (a + s * b) % 3 == 0:
                    pr = zmul(29, (5, -s), zpow3(29, (a, b)))
                    assert pr[0] % 27 == 0 and pr[1] % 27 == 0
        for a in range(25):
            for b in range(25):
                if (a + s * b) % 5 == 0:
                    pr = zmul(29, (3, -2 * s), zpow3(29, (a, b)))
                    assert pr[0] % 125 == 0 and pr[1] % 125 == 0
    # C_2 x C_2 (D=30): k | pi^2 for all k in {1, 2, 3, 5}
    for k in (1, 2, 3, 5):
        for a in range(k):
            for b in range(k):
                if (a * a + 30 * b * b) % k == 0:
                    sq = zmul(30, (a, b), (a, b))
                    assert sq[0] % k == 0 and sq[1] % k == 0
    # C_2 x C_2 (D=33): k | pi^2 for all k in {1, 2, 3, 6}
    for k in (1, 2, 3, 6):
        for a in range(k):
            for b in range(k):
                if (a * a + 33 * b * b) % k == 0:
                    sq = zmul(33, (a, b), (a, b))
                    assert sq[0] % k == 0 and sq[1] % k == 0
    # C_3 (D=31, c=8): k=2 div8 (N(1-w)=8, N(w)=8)
    for a in range(8):
        for b in range(8):
            if a % 2 == 0:
                pr = wmul(8, (1, -1), wpow3(8, (a, b)))
                assert pr[0] % 8 == 0 and pr[1] % 8 == 0
            if (a + b) % 2 == 0:
                pr = wmul(8, (0, 1), wpow3(8, (a, b)))
                assert pr[0] % 8 == 0 and pr[1] % 8 == 0
    # C_6 product div-by-2 when both norms even (D=26, 29)
    for d in (26, 29):
        for a1 in range(2):
            for b1 in range(2):
                if (a1 * a1 + d * b1 * b1) % 2 != 0:
                    continue
                for a2 in range(2):
                    for b2 in range(2):
                        if (a2 * a2 + d * b2 * b2) % 2 != 0:
                            continue
                        pr = zmul(d, (a1, b1), (a2, b2))
                        assert pr[0] % 2 == 0 and pr[1] % 2 == 0
    print("IDEAL_FREE_IDENTITIES_OK=1")

def has_zd_prim_rep(d, M):
    B = math.isqrt(M // d)
    assert M < d * (B + 1) * (B + 1)
    for b in range(0, B + 1):
        rem = M - d * b * b
        a = math.isqrt(rem)
        if a * a == rem and math.gcd(a, b) == 1:
            return True
    return False

def has_wc8_prim_rep(M):
    B = math.isqrt((4 * M) // 31)
    assert 4 * M < 31 * (B + 1) * (B + 1)
    for b in range(0, B + 1):
        rem = 4 * M - 31 * b * b
        u = math.isqrt(rem)
        if u * u == rem and u % 2 == b % 2:
            if math.gcd((u + b) // 2, b) == 1 or math.gcd(abs(u - b) // 2, b) == 1:
                return True
    return False

def verify_local_annihilations():
    # D=26 (C_6, ALL X : Int): 11 primes x {p, p^2} = 22 families
    p26 = [3, 5, 7, 17, 37, 43, 47, 71, 109, 131, 139]
    for p in p26:
        assert is_prime(p) and pow((-26) % p, (p - 1) // 2, p) == 1
        for M in (p, p * p):
            assert not has_zd_prim_rep(26, M) and not has_zd_prim_rep(26, 2 * M)

    # D=29 (C_6, even X : Int): 11 primes x {p, p^2} = 22 families
    p29 = [3, 5, 11, 13, 31, 43, 47, 53, 79, 109, 149]
    for p in p29:
        assert is_prime(p) and pow((-29) % p, (p - 1) // 2, p) == 1
        for M in (p, p * p):
            assert not has_zd_prim_rep(29, M) and not has_zd_prim_rep(29, 2 * M)

    # D=30 (C_2 x C_2, ALL X : Int) & D=33 (C_2 x C_2, even X : Int)
    def check_zd_c2c2(d, r1_primes, r2_primes, expected_cubes):
        u_cubes = sorted({(zpow3(d, (a, b))[0] % 9, zpow3(d, (a, b))[1] % 9)
                          for a in range(9) for b in range(9) if (a * a + d * b * b) % 3 != 0})
        assert u_cubes == expected_cubes, f"D={d} cubes mismatch: {u_cubes}"
        def blk9(mu):
            return all(zmul(d, mu, c)[0] % 9 != 1 for c in u_cubes)
        def blkrec(p, a, b, mu):
            if p % 3 != 1:
                return False
            invB = pow(b % p, p - 2, p)
            sMod = (a * invB) % p
            val = (mu[0] + mu[1] * sMod) % p
            if val == 0:
                return False
            invV = pow(val, p - 2, p)
            return pow((2 * invV) % p, (p - 1) // 3, p) != 1
        for r, plist in ((1, r1_primes), (2, r2_primes)):
            for p in plist:
                assert is_prime(p)
                Ba = math.isqrt(p)
                Bb = math.isqrt(p // d)
                assert p < (Ba + 1) ** 2 and p < d * (Bb + 1) ** 2
                reps = [(a, b) for a in range(-Ba, Ba + 1) for b in range(-Bb, Bb + 1) if a * a + d * b * b == p]
                assert len(reps) > 0
                for a, b in reps:
                    mu = (a, b) if r == 1 else zmul(d, (a, b), (a, b))
                    assert blk9(mu) or blkrec(p, a, b, mu), f"Not blocked: d={d} p={p} r={r} ({a},{b})"

    z30_r1 = [79, 151, 199, 241, 409, 439, 601, 631]
    z30_r2 = [31, 79, 199, 271, 409, 439, 601, 631]
    check_zd_c2c2(30, z30_r1, z30_r2, [(1, 0), (8, 0)])

    z33_r1 = [37, 157, 181, 229, 313, 397, 421, 433, 577, 661]
    z33_r2 = [37, 97, 157, 181, 229, 313, 397, 421, 433, 577, 661]
    check_zd_c2c2(33, z33_r1, z33_r2, [(1, 0), (1, 3), (1, 6), (8, 0), (8, 3), (8, 6)])

    # D=31 (c=8, C_3): 2 odd-X base (M=2, 4) + 10 even non-principal x 2 + 8 odd principal x 2 = 38 families!
    assert not has_wc8_prim_rep(2) and not has_wc8_prim_rep(4)
    p31_even = [5, 7, 19, 41, 59, 71, 97, 101, 103, 107]
    for p in p31_even:
        assert is_prime(p) and pow((-31) % p, (p - 1) // 2, p) == 1
        assert not has_wc8_prim_rep(p) and not has_wc8_prim_rep(p * p)
    p31_odd = [47, 67, 131, 149, 173, 227, 283, 293]
    for p in p31_odd:
        assert is_prime(p) and pow((-31) % p, (p - 1) // 2, p) == 1
        assert has_wc8_prim_rep(p)
        assert not has_wc8_prim_rep(2 * p) and not has_wc8_prim_rep(2 * p * p)

    c26 = 2 * len(p26)
    c29 = 2 * len(p29)
    c30 = len(z30_r1) + len(z30_r2)
    c31 = 2 + 2 * len(p31_even) + 2 * len(p31_odd)
    c33 = len(z33_r1) + len(z33_r2)
    tot = c26 + c29 + c30 + c31 + c33
    assert tot == 119
    print(f"LOCAL_ANNIHILATIONS_OK={tot} (26:{c26}, 29:{c29}, 30:{c30}, 31:{c31}, 33:{c33})")

def verify_exhaustion_1e8():
    primes145 = [p for p in range(2, 839) if is_prime(p)]
    assert len(primes145) == 145 and primes145[-1] == 829
    assert 839 ** 6 > 33 * 10 ** 16 + 1

    def is_pow_k(m, k):
        r = int(round(m ** (1.0 / k)))
        for c in range(max(1, r - 2), r + 3):
            if c ** k == m:
                return True
        return False

    def is_3full(m):
        if m <= 1:
            return m == 1
        for p in primes145:
            if m % p == 0:
                c = 0
                while m % p == 0:
                    m //= p
                    c += 1
                if c < 3:
                    return False
                if m == 1:
                    return True
        return is_pow_k(m, 3) or is_pow_k(m, 4) or is_pow_k(m, 5)

    L = 10 ** 8
    twofull = set()
    b = 1
    while b ** 3 <= L:
        a = 1
        b3 = b ** 3
        while a * a * b3 <= L:
            twofull.add(a * a * b3)
            a += 1
        b += 1

    tot_x = 0
    tot_cands = 0
    hits = 0
    for d in (26, 29, 30, 31, 33):
        ps = []
        tmp = d
        for p in range(2, 40):
            if tmp % p == 0:
                ps.append(p)
                while tmp % p == 0:
                    tmp //= p
        divs = [1]
        for p in ps:
            divs += [x * p for x in divs]
        xs = set()
        for s in divs:
            lim = L // s
            for M in twofull:
                if M <= lim:
                    X = s * M
                    if X % d == 0:
                        xs.add(X)
        for X in xs:
            for sign in (+1, -1):
                v = d * X * X + sign
                if v % 2 == 1 or v % 8 == 0:
                    tot_cands += 1
                    if is_3full(v):
                        hits += 1
        tot_x += len(xs)
    assert hits == 0 and tot_x == 29434 and tot_cands == 51629
    print(f"EXHAUSTION_1E8_OK=1 (unique_X={tot_x}, mod8_cands={tot_cands}, hits={hits})")

def verify_abc_and_residual_core():
    expected_abc = [
        (26, 798, 3040),
        (29, 813, 3107),
        (30, 818, 3129),
        (31, 822, 3149),
        (33, 831, 3189),
    ]
    for d, k4, k5 in expected_abc:
        M = d * 10 ** 16
        assert k4 ** 6 <= M < (k4 + 1) ** 6
        assert k5 ** 5 <= M < (k5 + 1) ** 5

    def is_sf(n):
        return n >= 1 and all(n % (p * p) != 0 for p in range(2, math.isqrt(n) + 1))

    rem = [n for n in range(1, 60) if is_sf(n) and n > 33]
    min_core = rem[0]
    min_prod = min(a * b for a in rem[:6] for b in rem[:6] if a < b and math.gcd(a, b) == 1)
    assert min_core == 34 and min_prod == 1190
    print(f"ABC_AND_RESIDUAL_CORE_OK=1 (min_core={min_core}, min_prod={min_prod})")

if __name__ == '__main__':
    t0 = time.time()
    verify_pari_class_groups()
    verify_ideal_free_identities()
    verify_local_annihilations()
    verify_exhaustion_1e8()
    verify_abc_and_residual_core()
    print(f"ALL_ROUND32_CERTS_PASSED=1 (elapsed={time.time() - t0:.2f}s)")
