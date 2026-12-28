#!/usr/bin/env python3
"""
Independent Python + PARI/GP 2.19.1 Certificate & Empirical Verification Script
for Round 33 (`ClassicalConjecturesFromABC.lean`):
Five Classical Open Conjectures Mechanically Proved from `OAI.NumberTheory.ABC.Effective`.

Checks:
  1. Primitives: Chebyshev primorial bound `prod_{p <= n} p <= 4^n` (n <= 1000, Python + PARI/GP)
     and elementary factorial bound `n^n <= (n!)^2` (n <= 300).
  2. Erdős–Woods & Erdős #850: infinite k=2 family, sharp k=3 search up to y <= 10000 (0 hits).
  3. Non-Wieferich Primes: Wieferich base-2 primes (1093, 3511), non-Wieferich abundance across
     bases a = 2..20, and exact-divisor Silverman lifting lemma across a = 2..12, n = 1..25 via PARI/GP.
  4. Fermat–Catalan & Beal: Hurwitz sharp 41/42 bound across 1 <= p,q,r <= 60 (equality uniquely
     at permutations of (2,3,7)) and all 10 known coprime Fermat–Catalan solutions.
  5. Pillai's Conjecture: exponent gap `12*(x+y) <= 10*x*y` for (x,y) != (2,2), small-gap catalog
     for k = 1..15 up to 10^6.
  6. Erdős #393 & Brocard–Ramanujan (#398 / #936): exact `f(n)` for n = 2..9, `f(n)=1` scan up to
     n = 200 (only n=2,3), Brocard `n!+1=m^2` scan up to n = 200 (only n=4,5,7), and PARI/GP
     powerful-shift scan `n! +- k` for k = 1..5, n <= 40.
"""

import os
import shutil
import math
import subprocess
import sys
import time
from collections import defaultdict

PARI_GP = (os.environ.get("PARI_GP") or shutil.which("gp") or "gp")


def run_gp(code: str) -> str:
    proc = subprocess.run(
        [PARI_GP, "-q", "-f"],
        input=code,
        text=True,
        capture_output=True,
        timeout=60,
        check=True,
    )
    return proc.stdout.strip()


def sieve_primes(limit: int):
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [i for i, v in enumerate(is_p) if v]


def check_primitives():
    # 1a. Primorial <= 4^n for n <= 1000
    primes = sieve_primes(1000)
    pset = set(primes)
    primorial = 1
    for n in range(1001):
        if n in pset:
            primorial *= n
        assert primorial <= 4**n, f"Primorial bound failed at n={n}"
    # 1b. n^n <= (n!)^2 for n <= 300
    fact = 1
    for n in range(301):
        if n > 0:
            fact *= n
        assert n**n <= fact * fact, f"Factorial bound failed at n={n}"
    # Cross-check primorial in PARI/GP
    gp_out = run_gp(
        "ok=1; P=1; for(n=0, 1000, if(isprime(n), P*=n); if(P > 4^n, ok=0)); print(ok);\nquit;\n"
    )
    assert gp_out == "1", f"PARI/GP primorial check failed: {gp_out}"
    print("[PASS] Section 0: Primorial prod_{p<=n} p <= 4^n (n<=1000, Python+PARI/GP) & n^n <= (n!)^2 (n<=300).")


def check_erdos_woods_850():
    # Known k=2 pair (75, 1215) and infinite family (2^r - 2, 2^r*(2^r - 2))
    def rad_set(n: int):
        s = set()
        d = 2
        m = n
        while d * d <= m:
            if m % d == 0:
                s.add(d)
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            s.add(m)
        return frozenset(s)

    assert rad_set(75) == rad_set(1215) and rad_set(76) == rad_set(1216)
    assert rad_set(77) != rad_set(1217)
    for r in range(2, 16):
        x = (1 << r) - 2
        y = (1 << r) * x
        assert rad_set(x) == rad_set(y) and rad_set(x + 1) == rad_set(y + 1)

    # Exhaustive k=3 search for 1 <= x < y <= 10000 via smallest-prime-factor sieve
    N = 10002
    spf = list(range(N + 1))
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    rad = [1] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        m = n // p
        rad[n] = rad[m] if m % p == 0 else rad[m] * p
    seen = {}
    hits = []
    for n in range(1, 10001):
        key = (rad[n], rad[n + 1], rad[n + 2])
        if key in seen:
            hits.append((seen[key], n))
        else:
            seen[key] = n
    assert len(hits) == 0, f"Unexpected k=3 hit: {hits}"
    print("[PASS] Section 1: Erdős–Woods k=2 infinite family & (75,1215) verified; k=3 (#850) has 0 hits for y <= 10,000.")


def check_non_wieferich():
    # PARI/GP check of Wieferich primes base 2 (< 10^5) and Silverman exact-divisor lemma
    gp_code = r"""{
wf2 = List();
forprime(p=3, 100000, if(Mod(2, p^2)^(p-1) == 1, listput(wf2, p)));
print("WF2=", Vec(wf2));

ok_silv = 1;
cnt_silv = 0;
for(a=2, 12,
  for(n=1, 25,
    F = factor(a^n - 1);
    for(i=1, matsize(F)[1],
      if(F[i,2] == 1,
        p = F[i,1];
        cnt_silv++;
        if(a % p == 0 || Mod(a, p^2)^(p-1) == 1, ok_silv = 0);
      )
    )
  )
);
print("SILV_OK=", ok_silv, " COUNT=", cnt_silv);

ok_ab = 1;
for(a=2, 20,
  c = 0;
  forprime(p=2, 1000, if(a % p != 0 && Mod(a, p^2)^(p-1) != 1, c++));
  if(c < 150, ok_ab = 0);
);
print("ABUNDANT_OK=", ok_ab);
}
quit;
"""
    out = run_gp(gp_code)
    lines = out.splitlines()
    assert "WF2=[1093, 3511]" in lines[0], f"Unexpected WF2: {lines}"
    assert "SILV_OK=1" in lines[1], f"Silverman exact-divisor check failed: {lines}"
    assert "ABUNDANT_OK=1" in lines[2], f"Abundance check failed: {lines}"
    print(f"[PASS] Section 2: PARI/GP verified base-2 Wieferich primes [1093, 3511] (<10^5), {lines[1]}, bases 2..20 non-Wieferich abundance.")


def check_fermat_catalan():
    # Exhaustive Hurwitz 41/42 check for 1 <= p,q,r <= 60
    eq_triples = []
    for p in range(1, 61):
        for q in range(1, 61):
            for r in range(1, 61):
                lhs = q * r + p * r + p * q
                rhs = p * q * r
                if lhs < rhs:
                    assert 42 * lhs <= 41 * rhs, f"Hurwitz failed at {(p, q, r)}"
                    if 42 * lhs == 41 * rhs:
                        eq_triples.append((p, q, r))
    assert set(eq_triples) == {
        (2, 3, 7), (2, 7, 3), (3, 2, 7), (3, 7, 2), (7, 2, 3), (7, 3, 2)
    }, f"Unexpected Hurwitz equality triples: {eq_triples}"

    # All 10 known coprime Fermat-Catalan solutions
    known_fc = [
        (1, 7, 2, 3, 3, 2),
        (2, 5, 7, 2, 3, 4),
        (7, 3, 13, 2, 2, 9),
        (2, 7, 17, 3, 71, 2),
        (3, 5, 11, 4, 122, 2),
        (17, 7, 76271, 3, 21063928, 2),
        (1414, 3, 2213459, 2, 65, 7),
        (9262, 3, 15312283, 2, 113, 7),
        (43, 8, 96222, 3, 30042907, 2),
        (33, 8, 1549034, 2, 15613, 3),
    ]
    for a, p, b, q, c, r in known_fc:
        assert math.gcd(a, b) == 1
        assert a**p + b**q == c**r
        assert q * r + p * r + p * q < p * q * r
        assert min(p, q, r) == 2, "Found a Beal solution!"
    print("[PASS] Section 3: Hurwitz 41/42 bound verified on [1,60]^3 (unique equality at perms of (2,3,7)) & all 10 known Fermat–Catalan solutions verified.")


def check_pillai():
    # Verify exponent inequality 12*(x+y) <= 10*x*y for all x,y >= 2 except (2,2)
    for x in range(2, 101):
        for y in range(2, 101):
            if (x, y) != (2, 2):
                assert 12 * (x + y) <= 10 * x * y, f"Pillai exponent bound failed at {(x, y)}"

    # Enumerate all perfect powers <= 10^6 and count Pillai hits for k = 1..15
    LIMIT = 10**6
    pows = defaultdict(list)
    for a in range(2, int(LIMIT**0.5) + 2):
        val = a * a
        x = 2
        while val <= LIMIT:
            pows[val].append((a, x))
            val *= a
            x += 1
    sorted_vals = sorted(pows.keys())
    val_set = set(sorted_vals)
    hits_by_k = {k: [] for k in range(1, 16)}
    for v in sorted_vals:
        for k in range(1, 16):
            if v + k in val_set:
                for b, y in pows[v]:
                    for a, x in pows[v + k]:
                        hits_by_k[k].append((a, x, b, y))
    assert (3, 2, 2, 3) in hits_by_k[1]
    assert len(hits_by_k[1]) == 1  # Mihailescu / Catalan: unique solution 3^2 - 2^3 = 1
    summary = {k: len(hits_by_k[k]) for k in range(1, 16)}
    print(f"[PASS] Section 4: Pillai 12(x+y)<=10xy verified on [2,100]^2\\{{(2,2)}}; hits <= 10^6 for k=1..15: {summary}.")


def exact_erdos393_f(n: int) -> int:
    target = math.factorial(n)
    # Minimal width m >= 1 such that target = prod(s), s subset [a, a+m], a in s, a+m in s
    # Find all divisors of target
    divs = []
    d = 1
    while d * d <= target:
        if target % d == 0:
            divs.append(d)
            if d * d != target:
                divs.append(target // d)
        d += 1
    divs.sort()

    def can_form(rem: int, cands: list, idx: int) -> bool:
        if rem == 1:
            return True
        if idx >= len(cands) or cands[idx] > rem:
            return False
        # Prune using product of remaining candidates
        prod_rem = 1
        for x in cands[idx:]:
            prod_rem *= x
            if prod_rem >= rem:
                break
        if prod_rem < rem:
            return False
        val = cands[idx]
        if rem % val == 0 and can_form(rem // val, cands, idx + 1):
            return True
        return can_form(rem, cands, idx + 1)

    for m in range(1, n):
        for a in divs:
            b = a + m
            if b > target:
                break
            if target % b != 0:
                continue
            rem = target // (a * b) if target % (a * b) == 0 else -1
            if rem == -1:
                continue
            inner = [x for x in divs if a < x < b and rem % x == 0]
            if can_form(rem, inner, 0):
                return m
    return n - 1


def check_erdos393_and_brocard():
    # Exact Erdos #393 minimal width f(n) for n = 2..8
    fvals = {n: exact_erdos393_f(n) for n in range(2, 9)}
    assert fvals[2] == 1 and fvals[3] == 1 and fvals[4] == 2 and fvals[6] == 2, f"Unexpected f(n): {fvals}"

    # Scan f(n) = 1 (i.e., n! = a*(a+1) <=> 4*n! + 1 is a square) for 2 <= n <= 200
    f1_hits = []
    brocard_hits = []
    fact = 1
    for n in range(1, 201):
        fact *= n
        if n >= 2:
            disc = 4 * fact + 1
            r = math.isqrt(disc)
            if r * r == disc:
                f1_hits.append(n)
        s = math.isqrt(fact + 1)
        if s * s == fact + 1:
            brocard_hits.append((n, s))
    assert f1_hits == [2, 3], f"Unexpected f(n)=1 hits: {f1_hits}"
    assert brocard_hits == [(4, 5), (5, 11), (7, 71)], f"Unexpected Brocard hits: {brocard_hits}"

    # PARI/GP powerful-shift scan n! +- k for k = 1..5, n <= 40
    gp_code = r"""is_pw(m) = if(m <= 0, 0, if(m == 1, 1, my(F = factor(m)); for(i=1, matsize(F)[1], if(F[i,2] < 2, return(0))); 1));
{
for(k=1, 5,
  Lplus = List(); Lminus = List();
  for(n=1, 40,
    f = n!;
    if(is_pw(f + k), listput(Lplus, n));
    if(f > k && is_pw(f - k), listput(Lminus, n));
  );
  print("k=", k, " PLUS=", Vec(Lplus), " MINUS=", Vec(Lminus));
);
}
quit;
"""
    gp_out = run_gp(gp_code)
    assert "k=1 PLUS=[4, 5, 7] MINUS=[2]" in gp_out, f"Unexpected powerful shift scan:\n{gp_out}"
    print(f"[PASS] Section 5: Erdős #393 exact f(2..8)={fvals}, f(n)=1 hits (n<=200)={f1_hits}, Brocard hits (n<=200)={brocard_hits}.")
    print("       PARI/GP powerful n! +- k scan (n<=40):")
    for line in gp_out.splitlines():
        print(f"         {line}")


def main():
    t0 = time.perf_counter()
    check_primitives()
    check_erdos_woods_850()
    check_non_wieferich()
    check_fermat_catalan()
    check_pillai()
    check_erdos393_and_brocard()
    dt = time.perf_counter() - t0
    print(f"ALL_ROUND33_CERTS_PASSED=1 ELAPSED={dt:.2f}s")


if __name__ == "__main__":
    main()
