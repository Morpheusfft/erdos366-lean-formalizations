#!/usr/bin/env python3
"""
Round 37 Independent Verification Certificate (Python + PARI/GP 2.19.1)
======================================================================
Independently verifies ALL mathematical facts, constants, survivor lists,
and structural bounds formalized in Round 37:
  `SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean`

Three Pillars Verified:
  Pillar A: k = 5 Regime B Super-Googolplex Bootstrap (> 10^(10^1345))
            - 15 Fibonacci bootstrap layers (Layer 1: d=72; Layer 2: 5 indices;
              Layer 3: 9 indices), 179 distinct odd primes p >= 7.
            - Verified via BOTH Python AND PARI/GP 2.19.1:
                isprime(p), p | F_d, p^2 ∤ F_d, p ∤ F_{d-1}, p != 5.
            - Exact 1343-digit product prod(p^2) | t, 1345-digit index n >= k5R37MinIndex,
              1346-digit exponent k5R37Exponent > 4 * 10^1345, hence
              10^(10^1345) < 10^(k5R37Exponent // 4) < 2^k5R37Exponent < min(n1, n2)!
  Pillar B: Higher Odd Indices k = 11, 13, 17, 19 Primorial-GCD 10^13 Sweep
            + Branch 3 Dual 6th-Power Obstructions
            - 30-prime Primorial P_11_19 (primes <= 139 excl {11,13,17,19}; 149^6 > 10^13+1).
            - Exhaustive scan of ALL 90,619 exact 3-full M <= 10^13:
              exact away-{11,13,17,19} survivor set is ONLY {(16,17,+1), (512,513,+1), (5832,5831,-1)}.
            - Exact v_p = 1 killers on Lean chebP/chebQ (chebP V 1 = 4V+1, chebQ V 1 = 4V+3):
                (17, V'=16):   79153 | chebP 16 8,   79153^2 ∤ chebP 16 8
                (17, V'=5831): 1087  | chebQ 5831 8, 1087^2  ∤ chebQ 5831 8
                (19, V'=512):  419   | chebP 512 9,  419^2   ∤ chebP 512 9
            - Height bounds: 11|k -> >10^149, 13|k -> >1.67e176, 17|k -> >4.29e230, 19|k -> >6.87e257.
            - Branch 3 dual 6th-power: q=11 -> {23,43} (da*db >= 989); q=19 -> {151,191} (da*db >= 28841).
  Pillar C: Lowest-Frontier 10^18 Primorial-GCD Annihilation (X <= 10^9)
            - P47 (60-bit unboxed scalar) + P1201 (197 primes <= 1201; 1213^6 > 3e18+1).
            - Exhaustive scan of ALL 67,231 2-full integers X <= 10^9:
              * n = X^2 (4|X):               42,212 candidates, 0 survivors -> n > 10^18 (K4<=1000, K5<=3981)
              * n = 2*X^2 or n+1 = 2*X^2:    59,876 X-values (119,752 checks), 0 survivors -> n > 2*10^18 (K4<=1122, K5<=4573)
              * n = 3*X^2 or n+1 = 3*X^2:    32,110 X-values (64,220 checks), 0 survivors -> n > 3*10^18 (K4<=1200, K5<=4959)
"""

import math
import os, shutil
import subprocess
import sys
import time

GP_EXE = os.environ.get("PARI_GP") or shutil.which("gp") or "gp"

LAYERS = [
    (72,     [7, 17, 19, 23, 107, 103681]),
    (504,    [13, 29, 83, 167, 211, 281, 421, 503, 1009, 1427, 14503, 31249]),
    (1224,   [67, 409, 919, 1223, 1597, 3469, 3571, 4283, 13159, 63443]),
    (1368,   [37, 113, 227, 229, 683, 797, 1367, 6841, 9349, 20521, 26449, 47881, 54833, 62929, 95419, 162451]),
    (1656,   [137, 139, 461, 691, 827, 829, 4969, 16561, 18077, 28657, 162563, 248401]),
    (7704,   [1283, 7703, 21401, 161783]),
    (6552,   [79, 103, 233, 467, 521, 727, 859, 1249, 1637, 16381, 21529, 26209, 29483, 29717, 90481, 135721, 193649, 232961]),
    (14616,  [59, 173, 347, 349, 1217, 2087, 2089, 7307, 7309, 19489, 20357, 31321, 36017, 40193, 48023, 97787, 187921, 208279, 215063]),
    (41832,  [499, 1493, 4649, 10457, 10459, 11621, 47809, 52291, 85159, 97607, 137447, 167329]),
    (84168,  [2003, 2339, 4007, 7013, 14029, 15031, 24049, 25717, 37409, 42083, 140281, 224449]),
    (106344, [2953, 3797, 9283, 11393, 22787, 35447, 35449, 155717]),
    (141624, [1123, 5059, 7867, 23603, 47207, 55639, 141623, 165229, 174221, 182089]),
    (82008,  [269, 1607, 1609, 3617, 4021, 4289, 6163, 6833, 9649, 13669, 82007, 82009, 91121, 116849]),
    (50616,  [73, 149, 443, 887, 1999, 2221, 2663, 4217, 4219, 4441, 5623, 11987, 12653, 17761, 25307, 25309, 29303, 39367, 42181, 67489, 146521]),
    (154584, [677, 6329, 24407, 25763, 149161]),
]

LAYER_PARENTS = {
    72:     [],
    504:    [7],
    1224:   [17],
    1368:   [19],
    1656:   [23],
    7704:   [107],
    6552:   [7, 13],
    14616:  [7, 29],
    41832:  [7, 83],
    84168:  [7, 167],
    106344: [7, 211],
    141624: [7, 281],
    82008:  [17, 67],
    50616:  [19, 37],
    154584: [19, 113],
}


def sieve_primes(n: int):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i : n + 1 : i] = [False] * len(range(i * i, n + 1, i))
    return [i for i, v in enumerate(s) if v]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def fib_pair_mod(n: int, m: int):
    """Exact (F_n % m, F_{n+1} % m) via 2x2 matrix binary exponentiation."""
    a, b, c, d = 1 % m, 1 % m, 1 % m, 0
    r0, r1, r2, r3 = 1 % m, 0, 0, 1 % m
    k = n
    while k > 0:
        if k & 1:
            r0, r1, r2, r3 = (
                (r0 * a + r1 * c) % m,
                (r0 * b + r1 * d) % m,
                (r2 * a + r3 * c) % m,
                (r2 * b + r3 * d) % m,
            )
        a, b, c, d = (
            (a * a + b * c) % m,
            (a * b + b * d) % m,
            (c * a + d * c) % m,
            (c * b + d * d) % m,
        )
        k >>= 1
    return r1, r0


def is_kth_power(n: int, k: int) -> bool:
    if n < 2:
        return True
    r = int(round(n ** (1.0 / k)))
    while (r + 1) ** k <= n:
        r += 1
    while r**k > n:
        r -= 1
    return r**k == n


def cheb_pq(V: int, t: int):
    """Exact Lean chebPQ convention: chebP V 1 = 4*V+1, chebQ V 1 = 4*V+3."""
    p, q = 1, 1
    for _ in range(t):
        p, q = (2 * V + 1) * p + 2 * V * q, (2 * V + 2) * p + (2 * V + 1) * q
    return p, q


def verify_pillar_a():
    print("[Pillar A] Verifying k = 5 Regime B Super-Googolplex Bootstrap (15 layers, 179 primes)...")
    seen = set()
    for d, ps in LAYERS:
        parents = LAYER_PARENTS[d]
        prod_p = 72
        for q in parents:
            assert q in seen, f"Parent prime {q} not unlocked before d={d}"
            prod_p *= q
        assert prod_p == d, f"Layer index mismatch: {prod_p} != {d}"
        assert len(set(parents)) == len(parents), f"Duplicate parents in {d}"
        for p in ps:
            assert p >= 7 and p % 2 == 1 and p != 5
            assert p <= 250000 and is_prime(p), f"{p} is not prime <= 250000"
            assert p not in seen, f"Duplicate prime {p}"
            f_p, f1_p = fib_pair_mod(d, p)
            f_p2, _ = fib_pair_mod(d, p * p)
            assert f_p == 0, f"{p} does not divide F_{d}"
            assert f1_p != 0, f"{p} divides F_{d+1} (hence F_{d-1})"
            assert f_p2 != 0, f"{p}^2 divides F_{d}"
            seen.add(p)

    all_ps = sorted(seen)
    assert len(all_ps) == 179
    Psq = 1
    Pcube = 1
    for p in all_ps:
        Psq *= p * p
        Pcube *= p * p * p
    n_min = 24 * Psq - 1
    exp_val = 20 * n_min - 2
    assert exp_val > 4 * 10**1345
    assert exp_val // 4 > 10**1345

    # Cross-verify ALL 179 primes via PARI/GP 2.19.1!
    gp_lines = [
        "fibmod(n, m) = { my(a=0, b=1, bits=binary(n), c, d); for(i=1, #bits, c=(a*((2*b-a)%m))%m; d=(a*a+b*b)%m; if(bits[i]==0, a=c; b=d, a=d; b=(c+d)%m)); [a%m, b%m]; }",
        "{",
        "  my(ok = 1, cnt = 0);",
    ]
    for d, ps in LAYERS:
        vec = "[" + ",".join(str(p) for p in ps) + "]"
        gp_lines.append(
            f"  foreach({vec}, p, if(!isprime(p) || p<7 || fibmod({d},p)[1]!=0 || fibmod({d},p)[2]==0 || fibmod({d},p*p)[1]==0, ok=0); cnt++);")
    gp_lines.append('  printf("GP_PILLAR_A_OK=%d CNT=%d\\n", ok, cnt);')
    gp_lines.append("}")
    gp_lines.append("quit")
    res = subprocess.run([GP_EXE, "-q"], input="\n".join(gp_lines), text=True, capture_output=True, check=True)
    out = res.stdout.strip()
    assert "GP_PILLAR_A_OK=1 CNT=179" in out, f"PARI/GP Pillar A failed: {out}"
    print(f"  OK: 179 distinct primes verified by Python + PARI/GP 2.19.1!")
    print(f"      Psq digits={len(str(Psq))}, n_min digits={len(str(n_min))}, exp digits={len(str(exp_val))} (> 4 * 10^1345)")
    print(f"      182 distinct prime cubes (2^3 * 3^3 * 5^3 * prod p^3, {len(str(2**3*3**3*5**3*Pcube))} digits) | min(n1, n2)")
    return True


def verify_pillar_b():
    print("[Pillar B] Verifying 10^13 away-{11,13,17,19} sweep, survivor killers, and Branch 3 bounds...")
    LIMIT = 10**13
    primes149 = sieve_primes(149)
    primes30 = [p for p in primes149[:-1] if p not in (11, 13, 17, 19)]
    assert len(primes30) == 30 and primes30[-1] == 139 and primes149[-1] == 149
    assert 149**6 > LIMIT + 1
    P30 = 1
    for p in primes30:
        P30 *= p

    # Generate all 3-full M <= 10^13
    cmax = int(round(LIMIT ** (1 / 5))) + 2
    bmax = int(round(LIMIT ** (1 / 4))) + 2
    sqf = [True] * (max(bmax, cmax) + 1)
    for p in range(2, int(len(sqf) ** 0.5) + 2):
        p2 = p * p
        for m in range(p2, len(sqf), p2):
            sqf[m] = False

    threefull = []
    for c in range(1, cmax + 1):
        if not sqf[c]:
            continue
        c5 = c**5
        if c5 > LIMIT:
            break
        for b in range(1, bmax + 1):
            if not sqf[b] or math.gcd(b, c) != 1:
                continue
            bc = c5 * (b**4)
            if bc > LIMIT:
                break
            amax = int(round((LIMIT // bc) ** (1 / 3))) + 1
            while amax**3 * bc > LIMIT:
                amax -= 1
            while (amax + 1) ** 3 * bc <= LIMIT:
                amax += 1
            for a in range(1, amax + 1):
                threefull.append(a**3 * bc)
    threefull.sort()
    assert len(threefull) == 90619

    def is_3full_away11_19(n):
        d = math.gcd(n, P30)
        if d > 1:
            d3 = d * d * d
            if n % d3 != 0:
                return False
            m = n // d3
            while True:
                h = math.gcd(m, d)
                if h == 1:
                    break
                m //= h
        else:
            m = n
        for q in (11, 13, 17, 19):
            while m % q == 0:
                m //= q
        if m <= 1:
            return True
        if m < 149**3:
            return False
        return is_kth_power(m, 3) or is_kth_power(m, 4) or is_kth_power(m, 5)

    survivors = []
    for M in threefull:
        if M + 1 <= LIMIT + 1 and is_3full_away11_19(M + 1):
            survivors.append((M, M + 1, +1))
        if M > 1 and is_3full_away11_19(M - 1):
            survivors.append((M, M - 1, -1))
    assert survivors == [(16, 17, 1), (512, 513, 1), (5832, 5831, -1)], f"Unexpected survivors: {survivors}"

    # Verify exact v_p = 1 killers on Lean chebP/chebQ for the 3 tiny survivors
    P8_16, Q8_16 = cheb_pq(16, 8)
    assert is_prime(79153) and 79153 != 17 and P8_16 % 79153 == 0 and P8_16 % (79153**2) != 0
    P8_5831, Q8_5831 = cheb_pq(5831, 8)
    assert is_prime(1087) and 1087 != 17 and Q8_5831 % 1087 == 0 and Q8_5831 % (1087**2) != 0
    P9_512, Q9_512 = cheb_pq(512, 9)
    assert is_prime(419) and 419 != 19 and P9_512 % 419 == 0 and P9_512 % (419**2) != 0

    # Verify height bounds for q = 11, 13, 17, 19 (V' > 10^13 => V'*(4*V'+1)^(q-1) > 4^(q-1) * 10^(13*q))
    assert 4**10 * 10**143 == 1048576 * 10**143 > 10**149
    assert 4**12 * 10**169 == 16777216 * 10**169 > 167 * 10**174
    assert 4**16 * 10**221 == 4294967296 * 10**221 > 429 * 10**228
    assert 4**18 * 10**247 == 68719476736 * 10**247 > 687 * 10**255

    # Verify Branch 3 dual 6th-power minimal pairs for q = 11 and q = 19
    p11 = [p for p in range(3, 200) if is_prime(p) and p % 4 == 3 and (p % 22 in (1, 21))]
    assert p11[:2] == [23, 43] and 23 * 43 == 989
    p19 = [p for p in range(3, 300) if is_prime(p) and p % 4 == 3 and (p % 38 in (1, 37))]
    assert p19[:2] == [151, 191] and 151 * 191 == 28841

    print("  OK: 90,619 exact 3-full M <= 10^13 scanned; exact 3 tiny survivors killed; all 4 height bounds & Branch 3 bounds verified!")
    return True


def verify_pillar_c():
    print("[Pillar C] Verifying 10^18 lowest-frontier annihilation (X <= 10^9: X^2+1, 2X^2+-1, 3X^2+-1)...")
    LIMIT = 10**9
    primes1201 = sieve_primes(1201)
    assert len(primes1201) == 197 and primes1201[-1] == 1201 and is_prime(1213)
    assert 1213**6 == 3185406083915736409 > 3 * 10**18 + 1
    P47 = 1
    for p in sieve_primes(47):
        P47 *= p
    assert P47 == 614889782588491410 < 2**60
    P1201 = 1
    for p in primes1201:
        P1201 *= p
    assert P1201 % P47 == 0

    bmax = int(round(LIMIT ** (1 / 3))) + 2
    sqf = [True] * (bmax + 1)
    for p in range(2, int(bmax**0.5) + 2):
        p2 = p * p
        for m in range(p2, bmax + 1, p2):
            sqf[m] = False

    twofull = []
    for b in range(1, bmax + 1):
        if not sqf[b]:
            continue
        b3 = b**3
        if b3 > LIMIT:
            break
        amax = math.isqrt(LIMIT // b3)
        for a in range(1, amax + 1):
            twofull.append(a * a * b3)
    twofull.sort()
    assert len(twofull) == 67231

    def is_3full_le_3e18(n):
        d0 = math.gcd(n, P47)
        if d0 > 1 and n % (d0 * d0 * d0) != 0:
            return False
        d = math.gcd(n, P1201)
        if d > 1:
            d3 = d * d * d
            if n % d3 != 0:
                return False
            x = n // d3
            while True:
                h = math.gcd(x, d)
                if h == 1:
                    break
                x //= h
        else:
            x = n
        if x <= 1:
            return True
        if x < 1213**3:
            return False
        return is_kth_power(x, 3) or is_kth_power(x, 4) or is_kth_power(x, 5)

    c_sq = 0
    c_2sq = 0
    c_3sq = 0
    for base in twofull:
        if base % 4 == 0:
            c_sq += 1
            assert not is_3full_le_3e18(base * base + 1), f"X^2+1 survivor at {base}"
            c_2sq += 1
            assert not is_3full_le_3e18(2 * base * base + 1), f"2X^2+1 survivor at {base}"
            assert not is_3full_le_3e18(2 * base * base - 1), f"2X^2-1 survivor at {base}"
            if base % 36 == 0:
                c_3sq += 1
                assert not is_3full_le_3e18(3 * base * base + 1), f"3X^2+1 survivor at {base}"
                assert not is_3full_le_3e18(3 * base * base - 1), f"3X^2-1 survivor at {base}"
            elif base % 3 != 0 and 3 * base <= LIMIT:
                X = 3 * base
                c_3sq += 1
                assert not is_3full_le_3e18(3 * X * X + 1), f"3X^2+1 survivor at {X}"
                assert not is_3full_le_3e18(3 * X * X - 1), f"3X^2-1 survivor at {X}"
        elif base % 2 == 1 and 2 * base <= LIMIT:
            X = 2 * base
            c_2sq += 1
            assert not is_3full_le_3e18(2 * X * X + 1), f"2X^2+1 survivor at {X}"
            assert not is_3full_le_3e18(2 * X * X - 1), f"2X^2-1 survivor at {X}"

    # Verify ABC constants
    assert 1000**6 <= 10**18 < 1001**6
    assert 3981**5 <= 10**18 < 3982**5
    assert 1122**6 <= 2 * 10**18 < 1123**6
    assert 4573**5 <= 2 * 10**18 < 4574**5
    assert 1200**6 <= 3 * 10**18 < 1201**6
    assert 4959**5 <= 3 * 10**18 < 4960**5

    print(f"  OK: 67,231 2-full bases <= 10^9 scanned: X^2+1 ({c_sq}), 2X^2+-1 ({c_2sq}x2={2*c_2sq}), 3X^2+-1 ({c_3sq}x2={2*c_3sq}) — ZERO survivors!")
    return True


def main():
    t0 = time.time()
    assert verify_pillar_a()
    assert verify_pillar_b()
    assert verify_pillar_c()
    print(f"ALL_ROUND37_CERTS_PASSED=1 (elapsed={time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
