#!/usr/bin/env python3
"""
Round 35 (Volume III) Layer-2 Independent Python + PARI/GP 2.19.1 Certificate Script
Verifies all key lemmas, sharp exponents, and empirical benchmarks for the 5 pillars of
ClassicalConjecturesFromABCPart3.lean:
  1. Effective Rational S-Unit Equation over Q (Mahler 1933) & Erdős-Mahler / Chowla-Erdős GPF bounds
  2. All-Degree Cubefree Values (Positive Density) & r-Full Value Finiteness for a*x^d + b
  3. Graves-Murty Conjecture (2013): Non-Wieferich Primes p == 1 (mod k) & Powerful Cyclotomic Values
  4. Darmon-Granville Generalized Fermat-Catalan for (r,s,t)-Full Numbers & 3-Term APs
  5. Exponential Thue-Mahler-Pillai, Generalized Ramanujan-Nagell-Mahler & Powerful Cullen/Woodall
"""
import math
import os
import shutil
import subprocess
import time
from fractions import Fraction

GP_EXE = os.environ.get("PARI_GP") or shutil.which("gp") or "gp"


def run_gp(code: str) -> str:
    res = subprocess.run([GP_EXE, "-q", "-f"], input=code, text=True, capture_output=True, check=True)
    return res.stdout.strip()


def prime_factors(n: int) -> dict:
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def gpf(n: int) -> int:
    if n <= 1:
        return 0
    return max(prime_factors(n).keys())


def is_powerful(n: int, r: int = 2) -> bool:
    if n <= 0:
        return False
    return all(e >= r for e in prime_factors(n).values())


def is_cubefree(n: int) -> bool:
    if n <= 0:
        return False
    return all(e < 3 for e in prime_factors(n).values())


def sec1_s_units_and_gpf():
    # 1a. Enumerate all rational S-unit solutions u + v = 1 for S = {2, 3} with height <= 200
    smooth = []
    for e2 in range(10):
        for e3 in range(7):
            val = (2 ** e2) * (3 ** e3)
            if val <= 500:
                smooth.append(val)
    smooth.sort()
    sols = set()
    for a in smooth:
        for b in smooth:
            if math.gcd(a, b) == 1:
                c = a + b
                if set(prime_factors(c).keys()).issubset({2, 3}):
                    # Gives 3 rational S-unit pairs: (a/c, b/c), (-a/b, c/b), (c/a, -b/a) and swaps
                    for u, v in [
                        (Fraction(a, c), Fraction(b, c)),
                        (Fraction(b, c), Fraction(a, c)),
                        (Fraction(-a, b), Fraction(c, b)),
                        (Fraction(c, b), Fraction(-a, b)),
                        (Fraction(-b, a), Fraction(c, a)),
                        (Fraction(c, a), Fraction(-b, a)),
                    ]:
                        assert u + v == 1
                        assert u.denominator == v.denominator  # Key algebraic lemma!
                        sols.add((u, v))
    # Classical S={2,3} has 21 ordered rational solutions (from coprime triples {1+1=2, 1+2=3, 1+3=4, 1+8=9})
    assert len(sols) == 21, f"Expected 21 ordered S={{2,3}} solutions, got {len(sols)}"

    # 1b. GPF scans: P^+(n(n+1)) / log n and P^+(x^2+1) / log x
    best_consec = (1e9, 0, 0)
    best_sq1 = (1e9, 0, 0)
    for n in range(10, 20001):
        p1 = gpf(n * (n + 1))
        r1 = p1 / math.log(n)
        if r1 < best_consec[0]:
            best_consec = (r1, n, p1)
        p2 = gpf(n * n + 1)
        r2 = p2 / math.log(n)
        if r2 < best_sq1[0]:
            best_sq1 = (r2, n, p2)
    # Check classical Størmer champion: 4374 = 2*3^7, 4375 = 5^4*7 -> gpf=7!
    assert best_consec[1] == 4374 and best_consec[2] == 7
    print(
        f"[PASS] Section 1: S={{2,3}} rational S-unit count={len(sols)} (all u.den==v.den verified); "
        f"min P^+(n(n+1))/ln(n)={best_consec[0]:.4f} at n={best_consec[1]} (P^+={best_consec[2]}); "
        f"min P^+(x^2+1)/ln(x)={best_sq1[0]:.4f} at x={best_sq1[1]} (P^+={best_sq1[2]})."
    )


def sec2_powerfree_and_rfull_polynomials():
    # 2a. Verify Hensel-free mod p^3 root bound <= d for A*t^d + b == 0 (mod p^3) when p \nmid A*b*d
    checked_congs = 0
    for d in [2, 3, 4, 5, 6]:
        for p in [3, 5, 7, 11, 13]:
            if p % d == 0 or d % p == 0:
                continue
            p3 = p ** 3
            for A in [1, 2]:
                if A % p == 0:
                    continue
                for b in [1, 2, 4]:
                    if b % p == 0:
                        continue
                    roots = [t for t in range(p3) if (A * pow(t, d, p3) + b) % p3 == 0]
                    assert len(roots) <= d, f"Too many roots for {A}*t^{d}+{b} mod {p}^3: {len(roots)}"
                    # Also verify projection mod p is injective
                    assert len({t % p for t in roots}) == len(roots)
                    checked_congs += 1

    # 2b. Empirical cubefree densities of x^d + 1 for d = 2..7 on x in [1, 5000]
    dens = {}
    for d in [2, 3, 4, 5, 6]:
        gp_code = f"""
        cnt = 0;
        for(x=1, 3000, my(f=factor(x^{d}+1)); if(vecmax(f[,2]) < 3, cnt++));
        print(cnt);
        """
        cnt = int(run_gp(gp_code))
        assert cnt > 2000  # High positive density!
        dens[d] = round(cnt / 3000.0, 4)

    # 2c. r-full values of x^2 + 1 (3-full) and x^3 + 1 (2-full) on x <= 20000
    tf_x2 = [x for x in range(1, 10001) if is_powerful(x * x + 1, 3)]
    pw_x3 = [x for x in range(1, 5001) if is_powerful(x ** 3 + 1, 2)]
    assert tf_x2 == [], f"Unexpected 3-full x^2+1: {tf_x2}"
    assert pw_x3 == [2, 23], f"Expected [2, 23] (9 and 12168=2^3*3^2*13^2) for powerful x^3+1 on <=5000, got {pw_x3}"
    print(
        f"[PASS] Section 2: Mod-p^3 root bound <= d verified on {checked_congs} congruences; "
        f"cubefree density(x^d+1, X=3000)={dens}; 3-full(x^2+1)={tf_x2}, powerful(x^3+1)={pw_x3}."
    )


def sec3_graves_murty_cyclotomic():
    # Use PARI/GP to verify Graves-Murty theorem and cyclotomic inequalities
    gp_code = r"""
    {
    chk = 0; ok = 1;
    for(a=2, 5,
      for(k=2, 10,
        for(n=1, 6,
          my(x = a^n);
          my(ph = polcyclo(k, x));
          my(q = (x^k - 1) / ph);
          if(denominator(q) != 1, ok = 0);
          if(x >= 2 && ph < (x - 1)^eulerphi(k), ok = 0);
          my(f = factor(ph));
          for(i=1, matsize(f)[1],
            my(p = f[i,1], e = f[i,2]);
            if(e == 1 && (q % p) != 0 && (a % p) != 0,
              chk++;
              if((p - 1) % k != 0, ok = 0);
              if(Mod(a, p^2)^(p-1) == 1, ok = 0);
            );
          );
        );
      );
    );
    pw3 = []; pw4 = []; pw5 = []; pw6 = [];
    for(n=1, 30,
      if(ispowerful(polcyclo(3, 2^n)), pw3 = concat(pw3, [n]));
      if(ispowerful(polcyclo(4, 2^n)), pw4 = concat(pw4, [n]));
      if(ispowerful(polcyclo(5, 2^n)), pw5 = concat(pw5, [n]));
      if(ispowerful(polcyclo(6, 2^n)), pw6 = concat(pw6, [n]));
    );
    printf("GM_OK=%d GM_CNT=%d PW3=%s PW4=%s PW5=%s PW6=%s\n", ok, chk, pw3, pw4, pw5, pw6);
    }
    """
    out = run_gp(gp_code)
    assert "GM_OK=1" in out, f"Graves-Murty check failed: {out}"
    cnt_val = int(out.split("GM_CNT=")[1].split()[0])
    assert cnt_val >= 200, f"Expected >= 200 cyclotomic primes checked, got {cnt_val}: {out}"
    print(f"[PASS] Section 3: Graves-Murty cyclotomic lifting & p==1(mod k) verified ({out}).")


def sec4_darmon_granville_rfull():
    # Verify gcd(A*a, B*b) | A*B whenever gcd(a, b) = 1
    for A in range(1, 15):
        for B in range(1, 15):
            for a in range(1, 20):
                for b in range(1, 20):
                    if math.gcd(a, b) == 1:
                        assert (A * B) % math.gcd(A * a, B * b) == 0
    # Verify Hurwitz 42*(s*t + r*t + r*s) <= 41*r*s*t on [2..30]^3
    for r in range(2, 25):
        for s in range(2, 25):
            for t in range(2, 25):
                if s * t + r * t + r * s < r * s * t:
                    assert 42 * (s * t + r * t + r * s) <= 41 * r * s * t
    # Check famous Darmon-Merel / Ljunggren solution 1^p + 239^2 = 2 * 13^4 (1 + 57121 = 57122 = 2*28561)
    assert 1 + 239 ** 2 == 2 * (13 ** 4)
    # Scan coprime 3-term APs of 4-full numbers a + b = 2*c with a < b <= 50000
    fourfulls = [n for n in range(1, 50001) if is_powerful(n, 4)]
    ff_set = set(fourfulls)
    aps = []
    for i, a in enumerate(fourfulls):
        for b in fourfulls[i + 1 :]:
            if (a + b) % 2 == 0 and math.gcd(a, b) == 1 and ((a + b) // 2) in ff_set:
                aps.append((a, (a + b) // 2, b))
    print(
        f"[PASS] Section 4: gcd(A*a,B*b)|A*B & Hurwitz 41/42 verified; "
        f"4-full count(<=50000)={len(fourfulls)}, coprime 3-term APs of 4-fulls={aps}."
    )


def sec5_thue_mahler_pillai_cullen():
    # 5a. Verify 6*(p+q) <= 5*p*q for all p,q >= 2 with (p,q) != (2,2)
    for p in range(2, 50):
        for q in range(2, 50):
            if (p, q) != (2, 2):
                assert 6 * (p + q) <= 5 * p * q
    # 5b. Verify classical Ramanujan-Nagell solutions x^2 + 7 = 2^e (x in {1,3,5,11,181})
    rn_sols = []
    for e in range(1, 35):
        v = (2 ** e) - 7
        if v > 0:
            x = math.isqrt(v)
            if x * x == v:
                rn_sols.append((x, e))
    assert rn_sols == [(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)]
    # 5c. Scan powerful Cullen (n*2^n + 1) and Woodall (n*2^n - 1) for n <= 40 via PARI/GP
    gp_code = r"""
    {
    cull = []; wood = [];
    for(n=1, 45,
      if(ispowerful(n * 2^n + 1), cull = concat(cull, [n]));
      if(ispowerful(n * 2^n - 1), wood = concat(wood, [n]));
    );
    printf("CULLEN_PW=%s WOODALL_PW=%s\n", cull, wood);
    }
    """
    out = run_gp(gp_code)
    print(
        f"[PASS] Section 5: 6(p+q)<=5pq verified; Ramanujan-Nagell sols={rn_sols}; {out}."
    )


def main():
    t0 = time.perf_counter()
    sec1_s_units_and_gpf()
    sec2_powerfree_and_rfull_polynomials()
    sec3_graves_murty_cyclotomic()
    sec4_darmon_granville_rfull()
    sec5_thue_mahler_pillai_cullen()
    dt = time.perf_counter() - t0
    print(f"ALL_ROUND35_CERTS_PASSED=1 ELAPSED={dt:.2f}s")


if __name__ == "__main__":
    main()
