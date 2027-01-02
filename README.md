# Lean 4 Formalizations of Fifteen Classical Conjectures from Effective ABC & Standalone Algebraic Obstructions for Erdős Problem #366

[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1%20%2B%20Mathlib-blue.svg)](abc_conjectures/)
[![Bare Lean 4.33.1](https://img.shields.io/badge/Bare%20Lean-4.33.1%20(Zero%20Mathlib)-blueviolet.svg)](erdos366_bare/)
[![Kernel Verified](https://img.shields.io/badge/leanchecker-EXIT%200%20%7C%200%20sorry%20%7C%200%20warnings-brightgreen.svg)](#verification--reproduction)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

This repository contains two complementary, 100% machine-checked Lean 4 formalization suites spanning **Rounds 21–40**, accompanied by **19 portable Python + PARI/GP 2.19.1 independent verification scripts** and detailed English proof documentation:

1. **Effective-ABC Classical Conjectures Suite (`abc_conjectures/`, Lean 4.34.1 + Mathlib + `leanchecker`)**:
   Links the unmodified upstream OpenAI effective $abc$ formalization `OAI.NumberTheory.ABC.Effective.log_radical_bound` (`github.com/openai/math`, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`) with self-contained algebraic and elementary number theory to mechanically verify **81 public theorems** (**0 errors, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, independently re-verified by `lake env leanchecker`**):
   - [**ClassicalConjecturesFromABC.lean**](abc_conjectures/ClassicalConjecturesFromABC.lean) (**Volume I — Round 33, 20 theorems**):
     1. **Full Erdős–Woods Conjecture (1981)**, **Erdős Problem #850** (`k = 3` finiteness), and **Woods First-Order Definability of Equality** in $(\mathbb{N}, \mid, +1)$.
     2. **Infinitude of Non-Wieferich Primes for Every Base $a \ge 2$** (Wieferich 1909 / Silverman 1988).
     3. **Full Fermat–Catalan Conjecture** ($1/p + 1/q + 1/r < 1$) and **Beal Conjecture Finiteness** (closing $(3,3,3)$ via Mathlib's `fermatLastTheoremThree`).
     4. **Full Pillai's Conjecture (1931 / 1945)** for every fixed non-zero gap $k$ ($\mathbb{N}$ and $\mathbb{Z}$ versions).
     5. **Full Erdős Problem #393** (`Tendsto erdos393_f atTop atTop`, disproof of `f(n) = 1` infinitely often, and $f(n) \ge \frac{1}{10}\ln n$) plus **Generalized Brocard–Ramanujan / Erdős #398**.
   - [**ClassicalConjecturesFromABCPart2.lean**](abc_conjectures/ClassicalConjecturesFromABCPart2.lean) (**Volume II — Round 34, 22 theorems**):
     6. **Marshall Hall's Conjecture (1971, Effective Asymptotic Form)** and **Generalized Pillai Power-Gap Lower Bounds**.
     7. **Full Modified Szpiro Conjecture (1981)** and **Frey Height Bounds** covering **both semistable and additive-reduction** minimal integral Weierstrass curves (proving the sharp valuation bound $\min(3\alpha, 2\beta) \le \alpha + \beta + 1$).
     8. **Infinitude of Non-Wall–Sun–Sun Primes** (Wall 1960 / Sun–Sun 1992, via `Zsqrtd 5`, quadratic reciprocity, and $\mathbb{Z}/p^2\mathbb{Z}$ Fibonacci lifting) plus **Finiteness of Powerful Fibonacci & Lucas Numbers**.
     9. **Complete Erdős Problem #936** (all four families $2^n \pm 1,\; n! \pm 1$) plus **Finiteness of Powerful Mersenne & Repunit Numbers**.
     10. **Erdős Problem #367** ($k = 3$ and all 3-term arithmetic progressions) plus **Sharp Adjacent $r$-Full Part Bounds** ($B_3(n)B_3(n+1) \le C n^{3/2+\varepsilon}$).
   - [**ClassicalConjecturesFromABCPart3.lean**](abc_conjectures/ClassicalConjecturesFromABCPart3.lean) (**Volume III — Round 35, 30 theorems**):
     11. **Mahler's (1933) Effective Rational $S$-Unit Equation Theorem** ($u + v = 1$ over $\mathbb{Q}$), **Erdős–Mahler Conjecture** ($P^+(n(n+1)) > \frac{1}{2}\ln n$), **Chowla–Erdős Conjecture** ($P^+(x^2+1) > \frac{2}{5}\ln x$), and power shifts $P^+(a x^m + b) > \frac{1}{4}\ln x$.
     12. **Positive Lower Density & Infinitude of Cubefree Values of $a x^d + b$ for ALL Degrees $d \ge 2$** (Granville-type, unconditionally open for $d \ge 6$) plus finiteness of $r$-full polynomial values when $1/d + 1/r < 1$.
     13. **Graves–Murty Conjecture (2013)**: infinitude of non-Wieferich primes $p \equiv 1 \pmod k$ for every $a \ge 2, k \ge 2$, plus finiteness of powerful cyclotomic values $\Phi_k(a^n)$.
     14. **Darmon–Granville (1995) Generalized Fermat–Catalan Conjecture** ($A x^p + B y^q = C z^r$ and $(r,s,t)$-full generalization) plus finiteness of coprime 3-term APs of 4-full numbers and perfect powers.
     15. **Exponential Thue–Mahler–Pillai Conjecture** ($|a x^p - b y^q| \in \mathbb{Z}_S^\times$), **Generalized Ramanujan–Nagell–Mahler Conjecture**, and finiteness of powerful Cullen & Woodall numbers.
   - [**Erdos366Unconditional.lean**](abc_conjectures/Erdos366Unconditional.lean) (**Round 22, 9 theorems**):
     Unconditional finiteness (`Set.Finite`) and reduction to bounded decidability for adjacent 3-full integers, full Erdős Problem #366 `(2-full, 3-full)` pairs, three consecutive powerful integers, and all adjacent $(r, s)$-full pairs with $1/r + 1/s < 1$.

2. **Zero-ABC, Zero-Mathlib Standalone Obstruction Library for Erdős Problem #366 (`erdos366_bare/`, Bare Lean 4.33.1, `import Lean` ONLY)**:
   Sixteen self-contained single-file Lean proofs (**Rounds 21, 23–32, and 36–40**, **~280,000 lines**, **0 errors, 0 warnings, strictly standard/zero axioms**) proving completely unconditional Diophantine, algebraic number-theoretic, real/imaginary quadratic cubic-reciprocity, Hasse-principle failure, and **super-googolplex** ($> 10^{10^{100}}$) Pell-Lucas Lifting-The-Exponent (LTE) obstructions **without using `abc` or Mathlib**:
   - **Global bound $n > 10^{14}$** (Round 36: 44-prime Primorial-GCD exhaustion of all 198,767 3-full integers $\le 10^{14}$), cascading unconditionally to `k = 3` Regime I $> 16 \times 10^{84}$, Regime II $> 432 \times 10^{84}$, $5 \mid k > 256 \times 10^{70}$, $7 \mid k > 4096 \times 10^{98}$.
   - **Lowest-frontier $10^{18}$ annihilation** (Round 37: 67,231 2-full bases $\le 10^9$): $n = X^2 > 10^{18}$, $2X^2 \pm 1 > 2 \times 10^{18}$ (10,000× jump), $3X^2 \pm 1 > 3 \times 10^{18}$; plus `k = 2` $n+1 = X^2 > 10^{22}$ and `k = 1` cores $a_0', b_0' \le 33$ via class-number $h \in \{1, 2, 3, 4, 6\}$ ideal-free rings (346 annihilations, pushing residual general `k = 1` cores to **$a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$**).
   - **High odd indices $k \ge 5$** (Rounds 36–37): **$k = 5$ Regime B super-googolplex bootstrap $> 10^{10^{1345}}$** (15-layer, 179-prime Fibonacci LTE cascade, zero ABC!, forcing 182 distinct prime cubes, 2,019 digits, to divide $\min(n_1, n_2)$); $7 \mid k$ Branch-3 dual 6th powers ($3{,}053 \le d_a d_b$); $q \in \{11, 13, 17, 19\}$ pushed to $> 10^{149}, 1.67 \times 10^{176}, 4.29 \times 10^{230}, 6.87 \times 10^{257}$ (Branch 3 $989 / 28{,}841 \le d_a d_b$).
   - **Deep Pure-Algebraic `k = 3` Breakthroughs (Rounds 38–40 — ZERO brute-force scanning!)**:
     - **Eleven zero-ABC super-googolplex Pell-Lucas families**: Regime I $\cap$ II & Regime II $V'+1 = y^2$ ($> 10^{10^{1185}}$, 125 primes); square-$V'$ Pell-3 ($> 10^{10^{593}}$); Pell-6 ($> 10^{10^{124}}$, 25 primes); Pell-2 ($m=2$ closed; $4\mid m > 10^{10^{315}}$ 70 primes; $6\mid m > 10^{10^{672}}$ 150 primes; $10\mid m > 10^{10^{153}}$ 41 primes; $14\mid m > 10^{10^{167}}$ 41 primes); `hmin` Regime II **100% four-parity closure** of $V' = 2^a 3^b Y^2$ ($> 10^{10^{124}}$); and **Round 40's generic Pell-$D$ ($D \in \{5, 10, 15, 30\}$) achieving 100% four-parity UNCONDITIONAL closure of ALL $V' = 2^a 3^b 5^{2t+1} Y^2$ in BOTH Regime I & Regime II past $> 10^{10^{141}}$ (ZERO `hmin`, ZERO ABC!)**.
     - **Exact cubic-reciprocity IFFs in three quadratic UFDs**: $\mathbb{Z}[\omega]$ ($4p = L^2 + 243 N^2$, strict complementary $7/9$ vs $8/9$ annihilation under `hmin`), from-scratch **real quadratic norm-Euclidean UFD $\mathbb{Z}[\sqrt{6}]$** ($A^2 - 486 B^2 = \pm p$, closing Regime II $4V'+1 \ne y^3$, all `IsZ6CubicRes3Prime` products, and $7/9$ of single primes, killing $197, 269, 557$), and $\mathbb{Z}[\sqrt{-2}]$ ($A^2 + 162 B^2$ / $81 A^2 + 2 B^2$, multi-prime Hasse-principle failure $x^2 + 2 \ne 9 c^3 m$, and $4/9$ mod-9 ring-homomorphism kill).
     - **Five infinite global-vs-local kernel families & Pell-2 $\Phi_{12}$ 17/18 kill (Round 40)**: Three infinite families of genuine integral Hasse-principle failures unconditionally closing $3d = a^2+2$ ($97, 409, \dots$), $d = 3b^2+1$ ($193, 433, \dots$), and $e = 4b^2-1$ ($323 = 17 \cdot 19, \dots$); two infinite global-vs-local mod-3 rigidity families totally closing $e = 9c^2+2$ (killing **$e = 11, 83, \dots$** in Regime I) and $d = 27c^2-2$ (killing **$d = 241, \dots$** in Regime II) at ALL heights under `hmin`; Regime I Pell-2 residual branch ($m \ge 22$) 4-factor powerful decomposition + $\Phi_{12}(h) \implies p \equiv 1 \pmod{12}$ giving **17/18 annihilation** ($p \equiv 1 \pmod{36} \land 73 \le p$, killing $271, 307, 523$); plus self-contained $\mathbb{Z}[i]$ UFD and Lebesgue cubes ($y^2 + 1 \ne z^3$) for Regime I square-factor obstructions.

---

## Strict Academic Honesty & Credit Boundary

We explicitly separate **classical mathematical priority**, **upstream OpenAI proofs**, **our formalization & zero-ABC contributions**, and **remaining open problems**:

1. **Classical Mathematical Priority ("$abc \implies$ Conjecture")**:
   The mathematical implications from the $abc$ conjecture to each of the 15 conjectures in `abc_conjectures/` were discovered and published in classical number theory:
   - *Erdős–Woods & #850*: Langevin (1993)
   - *Non-Wieferich Primes ($a \ge 2$)*: Silverman (1988); *Graves–Murty ($p \equiv 1 \pmod k$)*: Graves–Murty (2013)
   - *Fermat–Catalan, Beal Finiteness & Darmon–Granville*: Darmon–Granville (1995), Granville (1998), Tijdeman–Zagier
   - *Pillai & Exponential Thue–Mahler–Pillai*: Classical $abc$ corollaries (Granville / Waldschmidt / Bugeaud)
   - *Erdős #393, Brocard–Ramanujan (#398), #936 & Powerful Recurrences*: Overholt (1993), Dabrowski (1996), Luca (2002), Ribenboim–Walsh
   - *Marshall Hall (1971) & Modified Szpiro (1981)*: Hall (1971), Szpiro (1981), Oesterlé–Masser (1985), Frey (1986)
   - *Non-Wall–Sun–Sun Primes*: Wall (1960), Sun–Sun (1992), Silverman / Ribenboim
   - *Erdős #366 & #367*: Granville (1998), Mollin–Walsh (1986), Erdős (1976)
   - *Mahler $S$-Units, Erdős–Mahler, Chowla–Erdős & Cubefree Polynomial Values*: Mahler (1933), Stewart (1984), Granville (1998)

2. **Upstream OpenAI Dependency & Prior Releases**:
   - Inside Lean 4.34.1 + `leanchecker`, every theorem in `abc_conjectures/` is 100% unconditional (`[propext, Classical.choice, Quot.sound]`), resting on OpenAI's unmodified `OAI.NumberTheory.ABC.Effective.log_radical_bound` (`openai/math`, Dec 11, 2026). External peer review of the upstream effective $abc$ formalization is transparently noted as an upstream premise.
   - Note that `openai/math` (Dec 14, 2026) already published stronger *zero-solution* formalizations for **Beal's Conjecture** and **Erdős–Mollin–Walsh** (three consecutive powerful numbers). None of our other 14 classical conjecture formalizations in Volumes I–III nor any of the 16 standalone zero-ABC files in `erdos366_bare/` appear in `openai/math`.

3. **What Remains Open**:
   - The original existence question for **Erdős Problem #366 (weaker variant)**—whether there exists *any* positive integer $n > 0$ such that both $n$ and $n + 1$ are 3-full—remains **open**. The target file [`proofs/Erdos366.erdos_366.variants.weaker.lean`](proofs/Erdos366.erdos_366.variants.weaker.lean) is preserved untouched with its `sorry` on line 9.
   - In `k = 3`, the remaining open subregions are explicitly delineated: generic non-$2^a 3^b Y^2$ / non-$2^a 3^b 5^{2t+1} Y^2$ states in Regime I ($> 16 \times 10^{84}$, residual Pell-2 odd-double indices $m = 2t \ge 22$ with $3, 5, 7 \nmid t$, remaining kernels $e \in \{19, 43, 51, 59, 67, \dots\}$), Regime II ($> 432 \times 10^{84}$, remaining kernels $d \in \{73, 121, \dots\}$ and $2/9$ prime survivors), Regime III ($> 16 \times 10^{42}$), and values above the super-googolplex thresholds.

---

## Detailed Mathematical Reasoning & Proof Walkthrough

For an exhaustive theorem-by-theorem line index across all 175+ public theorems, see [**PROOF_ARCHITECTURE.md**](PROOF_ARCHITECTURE.md).

### Part A: Fifteen Classical Conjectures from Effective ABC (`abc_conjectures/`)

#### Volume I ([`ClassicalConjecturesFromABC.lean`](abc_conjectures/ClassicalConjecturesFromABC.lean) — Round 33, 20 Theorems)

- **Polymorphic-`B` Pure-`Nat` Effective ABC Packaging (`EffectiveABCPow`, [`effective_abc_pow`](abc_conjectures/ClassicalConjecturesFromABC.lean#L176))**:
  Wraps `OAI.NumberTheory.ABC.Effective.log_radical_bound` into a pure-`Nat` predicate $a + b = c \land \gcd(a,b) = 1 \land B \le c \implies c^{q-p} < \mathrm{rad}(abc)^q$ for all $0 < p,\; 2p < q$, using $1 \le \ln 3$ so `3 ^ heightThreshold (p / q)` is never unfolded inside arithmetic tactics.
- **Erdős's 1932 Chebyshev Primorial Bound ([`primorial_le_four_pow`](abc_conjectures/ClassicalConjecturesFromABC.lean#L217))**: $\prod_{p \le n} p \le 4^n$ by strong induction via $\binom{2m+1}{m} \le 4^m$ with zero analytic prime number theory.
- **Conjectures 1–5**:
  1. **Erdős–Woods & #850** ([`L511–L548`](abc_conjectures/ClassicalConjecturesFromABC.lean#L511-L548)): $1 + v(v+2) = (v+1)^2$ with $\mathrm{rad} \mid (v - u) < v$ under ABC ($\eta = 1/3$) bounds $v < B$; choosing any prime $p \ge B + 3$ gives a uniform Erdős–Woods constant $k = p$.
  2. **Non-Wieferich Primes ($a \ge 2$)** ([`L552–L804`](abc_conjectures/ClassicalConjecturesFromABC.lean#L552-L804)): Exact multiplicity-1 $\mathrm{ZMod}(p^2)$ lifting shows every prime with $v_p(a^N - 1) = 1$ is non-Wieferich; splitting $a^N - 1 = u v$ ($v$ powerful) and applying ABC ($\eta = 1/3$) to $1 + (a^N - 1) = a^N$ forces $a^N < (aP)^6$, contradiction.
  3. **Fermat–Catalan & Beal Finiteness** ([`L806–L1035`](abc_conjectures/ClassicalConjecturesFromABC.lean#L806-L1035)): Hurwitz's sharp pure-`Nat` bound $42(qr+pr+pq) \le 41 pqr$ paired with ABC at $\eta = 1/84$ bounds $c^r < B$; Mathlib's `fermatLastTheoremThree` closes the critical $(3,3,3)$ boundary for Beal.
  4. **Pillai's Conjecture** ([`L1037–L1193`](abc_conjectures/ClassicalConjecturesFromABC.lean#L1037-L1193)): For $(x, y) \ne (2, 2)$, $12(x+y) \le 10xy$ and gcd-reduction of $k + b^y = a^x$ under ABC ($\eta = 1/12$) gives $a^x \le \max(kB, k^{23}, k^2)$.
  5. **Erdős #393 & Generalized Brocard #398** ([`L1195–L1630`](abc_conjectures/ClassicalConjecturesFromABC.lean#L1195-L1630)): Combining `primorial_le_four_pow`, $n^n \le (n!)^2$, and ABC ($\eta = 1/3$) yields $n^n \le (B^2 m^5)^{m+1} (64^{m+1})^n$, giving both divergence `Tendsto erdos393_f atTop atTop` and $f(n) \ge \frac{1}{10}\ln n$.

#### Volume II ([`ClassicalConjecturesFromABCPart2.lean`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean) — Round 34, 22 Theorems)

6. **Marshall Hall (1971) & Generalized Pillai Gaps ([`L379–L482`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L379-L482))**:
   Applying ABC at arbitrary small $\eta = p/q$ to the gcd-reduced triple of $x^3 - y^2 = k$ ($\neq 0$) bounds $|x^3 - y^2| \gg |x|^{1/2 - \varepsilon}$ effectively for all $\varepsilon > 0$ (`hall_conjecture_effective`), generalizing uniformly to $|x^a - y^b|$ for all $a, b \ge 2$ with $1/a + 1/b < 1$.
7. **Full Modified Szpiro Conjecture (1981) & Frey Height Bound ([`L1108–L1169`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1108-L1169))**:
   From the Weierstrass discriminant identity $c_4^3 - c_6^2 = 1728 \Delta$, we prove the **sharp minimal-model valuation inequality** $\min(3\alpha, 2\beta) \le \alpha + \beta + 1$ for every prime $p \ge 5$ (covering **both semistable and additive reduction** without restricting to semistable curves!). Dividing out $g = \gcd(c_4^3, c_6^2)$ keeps $\mathrm{rad}(c_4 c_6 \Delta / g) \le 6 \cdot N_E$ controlled by the radical conductor, yielding $|\Delta| \le C_\varepsilon N_E^{6 + \varepsilon}$ (`szpiro_conjecture_general_minimal`, `szpiro_conjecture_semistable`).
8. **Infinitude of Non-Wall–Sun–Sun Primes & Powerful Fibonacci/Lucas Numbers ([`L1371–L2089`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1371-L2089))**:
   Using `Zsqrtd 5` and quadratic reciprocity, we prove exact rank-of-apparition divisibility $p \mid F_{p - (p/5)}$ (`fib_dvd_wallSunSunIndex`) and a $\mathbb{Z}/p^2\mathbb{Z}$ Fibonacci lifting lemma showing every prime with $v_p(F_m) = 1$ is non-Wall–Sun–Sun. Applying ABC to the Cassini-Lucas identity $5 F_m^2 \pm 4 = L_m^2$ proves infinitude of non-Wall–Sun–Sun primes and finiteness of powerful Fibonacci and Lucas numbers.
9. **Complete Erdős #936 & Powerful Mersenne/Repunit Numbers ([`L2230–L2263`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2230-L2263))**:
   Finiteness of powerful values in all four #936 families ($2^n \pm 1,\; n! \pm 1$) plus powerful Mersenne numbers and base-$b$ repunits $(b^n - 1)/(b - 1)$.
10. **Erdős #367 ($k = 3$ & 3-Term APs) & Adjacent $r$-Full Part Bounds ([`L2479–L2671`](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2479-L2671))**:
    Using the exact radical–$r$-full-part identity $\mathrm{rad}(m)^r B_r(m)^{r-1} \le m^r$ (`radical_pow_mul_rFullPart_le`) on the arithmetic-progression identity $d^2 + (n - d)(n + d) = n^2$ gives effective upper bounds for $B_r(n - d) B_r(n) B_r(n + d)$ and the sharp adjacent 3-full bound $B_3(n) B_3(n + 1) \le C n^{3/2 + \varepsilon}$.

#### Volume III ([`ClassicalConjecturesFromABCPart3.lean`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean) — Round 35, 30 Theorems)

11. **Mahler (1933) Rational $S$-Unit Equation, Erdős–Mahler & Chowla–Erdős ([`L262–L557`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L262-L557))**:
    Clearing denominators in $u + v = 1$ ($u, v \in \mathbb{Q}_S^\times$) produces a coprime $S$-unit triple whose radical is bounded by $\prod_{p \in S} p$, closing Mahler's effective $S$-unit theorem; combining `radical_le_four_pow_gpf` ($\mathrm{rad}(m) \le 4^{P^+(m)}$) with ABC gives $P^+(n(n+1)) > \frac{1}{2}\ln n$, $P^+(x^2+1) > \frac{2}{5}\ln x$, and $P^+(a x^m + b) > \frac{1}{4}\ln x$.
12. **Cubefree Values of $a x^d + b$ for All Degrees $d \ge 2$ ([`L696–L1292`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L696-L1292))**:
    Splitting cube divisors $p^3 \mid a x^d + b$ at a cutoff $Y$ into a local sieve over $p \le Y$ (at most $d$ roots mod $p^3$ per prime) and an ABC tail over $p > Y$ proves **positive lower density** and infinitude of cubefree values for every degree $d \ge 2$ (unconditionally open for $d \ge 6$), alongside finiteness of $r$-full values when $1/d + 1/r < 1$.
13. **Graves–Murty Conjecture (2013) & Powerful Cyclotomic Values ([`L1666–L1705`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1666-L1705))**:
    Using cyclotomic polynomials $\Phi_k(a^n)$ and lifting primes $p \mid \Phi_k(a^n)$ of exact multiplicity 1 ($p \equiv 1 \pmod k$), ABC on $a^{kn} - 1$ proves infinitely many non-Wieferich primes $p \equiv 1 \pmod k$ for all $a \ge 2, k \ge 2$ and finiteness of powerful $\Phi_k(a^n)$.
14. **Darmon–Granville Generalized Fermat–Catalan & 3-Term APs ([`L1990–L2080`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1990-L2080))**:
    Generalizes Hurwitz $41/42$ and ABC to $A x^p + B y^q = C z^r$ and $(r,s,t)$-full triples with $1/r + 1/s + 1/t < 1$, yielding finiteness of coprime 3-term arithmetic progressions of 4-full integers and of perfect powers.
15. **Exponential Thue–Mahler–Pillai, Ramanujan–Nagell–Mahler & Powerful Cullen/Woodall ([`L2179–L2483`](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2179-L2483))**:
    Finiteness of $|a x^p - b y^q| \in \mathbb{Z}_S^\times$ for $1/p + 1/q < 1$, generalized Ramanujan–Nagell–Mahler equations, and powerful Cullen ($n 2^n + 1$) and Woodall ($n 2^n - 1$) numbers.

---

### Part B: Zero-ABC, Zero-Mathlib Standalone Obstructions for Erdős Problem #366 (`erdos366_bare/`)

Every file in `erdos366_bare/` imports **only** `import Lean` (Bare Lean 4.33.1, zero Mathlib, zero `abc`, zero `Real`, zero `native_decide`, zero `set_option`). Any consecutive 3-full pair $(n, n+1)$ yields a canonical Pell witness $a_0' X^2 - b_0' Y^2 = \pm 1$ with squarefree coprime core $(a_0', b_0')$ and fundamental unit exponent $k \ge 1$.

#### B.1 Global & High-Odd / Small-Core Frontiers (Rounds 21, 23–32, 36–37)

- **Round 36 ([`OddIndexK5K7AndGlobal1e14Obstructions.lean`](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean), 21,617 lines, 24 theorems)**:
  - 44-prime Primorial-GCD engine + 118 pure-kernel certificates exhaust all **198,767** 3-full integers $\le 10^{14}$ (226,316 neighbor checks), pushing global $n > 10^{14}$ (`global_adjacent_threefull_gt_1e14`) and cascading unconditionally to `k = 3` all-branches $> 16 \times 10^{42}$, Regime I $> 16 \times 10^{84}$, Regime II $> 432 \times 10^{84}$, $5 \mid k > 256 \times 10^{70}$, $7 \mid k > 4096 \times 10^{98}$.
  - Negative Pell-5 mod-8 miracle ($X^2 + 1 = 5 Y^2 \implies Y \equiv 1 \pmod 8$) rules out $P_5(V') = 5 z^2$ unconditionally, proving universal `k = 5` 6th powers ($209 \le d_a d_b$ in Regime A) and a double-exponential zero-ABC bound $> 2^{1.597 \times 10^{26}} > 10^{4.809 \times 10^{25}}$ in Regime B via $16 u_n = F_{72t} L_{72t \pm 3}$ and mod-$p^3$ Fibonacci LTE.
  - Universal odd Chebyshev mod-4 parity, Branch-3 dual 6th powers for all primes $q \equiv 3 \pmod 4$ ($k = 7:\; 3{,}053 \le d_a d_b$), and universal minimal-counterexample `hmin` $q$-adic valuation pinning $v_q(V'(V'+1)) \in \{1, 2\}$ (locking `k = 3` Regime II to exact $v_3(V') = 2$).
- **Round 37 ([`SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean`](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean), 14,464 lines, 16 theorems)**:
  - **Super-Googolplex `k = 5` Regime B Bootstrap**: Formalizes strict $O(\log n)$ modular $2 \times 2$ matrix power `fibPairMod`, certifying **179 distinct odd primes** across a **15-layer** Lucas LTE cascade (1,343-digit squared product) to force $\min(n_1, n_2) > 10^{1.1829 \times 10^{1345}} > 10^{10^{1345}}$ (zero ABC!) and **182 distinct prime cubes** (2,019 digits) dividing $\min(n_1, n_2)$.
  - **High Odd Indices $q \in \{11, 13, 17, 19\}$**: Exhausts all 90,619 3-full integers $\le 10^{13}$ (killing all 3 tiny away-$q$ survivors) to push $V' > 10^{13}$, cascading to $11 \mid k > 10^{149}$ (Branch 3 $989 \le d_a d_b$), $13 \mid k > 1.67 \times 10^{176}$, $17 \mid k > 4.29 \times 10^{230}$, and $19 \mid k > 6.87 \times 10^{257}$ (Branch 3 $28{,}841 \le d_a d_b$).
  - **Lowest-Frontier $10^{18}$ Annihilation**: Dual-level Primorial-GCD scan over all 67,231 2-full bases $\le 10^9$ pushes $n = X^2 > 10^{18}$, $2X^2 \pm 1 > 2 \times 10^{18}$ (10,000× jump), and $3X^2 \pm 1 > 3 \times 10^{18}$.

#### B.2 Deep Pure-Algebraic `k = 3` Breakthroughs (Rounds 38–40 — ZERO Brute-Force Scanning!)

- **Round 38 ([`CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean`](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean), 12,853 lines, 18 theorems)**:
  - **Triple-Family Unified Pell-3 Super-Googolplex Engine**: Strict $O(\log k)$ Pell-3 modular matrix power `tuPairMod`, complete Pell-3 parametrization, and unified mod-$p^2$/mod-$p^3$ Lucas LTE certifying **124 + 1 = 125 distinct odd primes** across an 11-layer `d = 14` cascade:
    - *Family 1* (Regime I $\cap$ II: $4V'+1=x^2 \land 4V'+3=3z^2$) and *Family 2* (Regime II square endpoint $V'+1 = y^2$): **$> 10^{10^{1185}}$** + 127 distinct prime cubes (1,779 digits) dividing $\min$, zero `hmin`, zero ABC!
    - *Family 3* ($V' = 2^{2r} 3^b Y^2$): opposite parity impossible; matching parity **$> 10^{10^{593}}$** + 125 odd prime 4th powers (2,369 digits) dividing $\min$.
    - Decouples Regime I & II below $10^{10^{1185}}$ and proves dual 6th-power prime laws ($p_Q \ge 11,\; p_P \ge 5$).
  - **$\mathbb{Z}[\sqrt{-2}]$ Genuine Integral Hasse-Principle Failure**: $13^2 + 2 \equiv 9 \cdot 1^3 \pmod{81}$ is locally solvable, yet globally $x^2 + 2 \ne 9 y^3$, unconditionally closing $4V'+3 \ne 3^{3m} y^3, 3^{3m+2} y^3$.
  - **Exact Euler–Gauss Cubic Residuacity of 3 IFF in $\mathbb{Z}[\omega]$**: $\mathrm{eisMod9Unit}(\pi) \iff \mathrm{IsCubicRes3Prime}(p)$ ($4p = L^2 + 243 N^2$), yielding strict complementary annihilation at `hmin` ($v_3(V') = 2$): Regime II kills $7/9$ of single primes ($p \ge 19$) and all `IsCubicRes3Prime` products; Branch 4 kills $8/9$ of $p \equiv 1 \pmod 6$ primes, forcing `IsCubicRes3Prime p ∧ 73 ≤ p` — strictly disjoint survivor sets!
- **Round 39 ([`CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean`](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean), 15,189 lines, 19 theorems)**:
  - **Real Quadratic Norm-Euclidean UFD $\mathbb{Z}[\sqrt{6}]$**: Built from scratch in Bare Lean 4 via a dual-candidate norm-division algorithm (offsetting by $\pm N$ whenever $|r_a^2 - 6 r_b^2| \ge N^2$), complete Pell-6 parametrization ($N(u) \ne -1$ mod 3), 6-element mod-9 unit/cube subgroup, and exact IFF $\mathrm{z6Mod9UnitCube}(\pi) \iff \mathrm{IsZ6CubicRes3Prime}(p)$ ($A^2 - 486 B^2 = \pm p$). In `hmin` Regime II ($4V'+1 = 3z^2 - 2$), proves $4V'+1 \ne y^3$, kills all `IsZ6CubicRes3Prime` products, and annihilates $7/9$ of single primes ($19 \le p$, certifying kills on $197, 269, 557$).
  - **$\mathbb{Z}[\sqrt{-2}]$ Exact IFF, Multi-Prime Hasse Failure & $4/9$ Kill**: Proves exact IFF ($p = A^2 + 162 B^2$ or $81 A^2 + 2 B^2$), multi-prime Hasse-principle failure $x^2 + 2 \ne 9 c^3 m$ (for arbitrary `IsZ2CubicRes3Prime` products $m$, despite mod-81 solvability at $89, 163$), $9 \mid V'$ ring homomorphisms $\varphi_\pm(a + b\sqrt{-2}) = (a \pm 4b) \bmod 9$ killing $4/9$ of primes (including $17, 19, 73, 83, 107, 113, 131$), and unconditional closures $V'+1 \ne 3^a y^2, 3^{3m \pm 1} y^3$.
  - **Pell-6 & Pell-2 Dual Super-Googolplex Engines + `hmin` Regime II Four-Parity Closure**: Strict $O(\log k)$ Pell-6 (5 layers, 24+1=25 primes, **$> 10^{10^{124}}$**, 495-digit 4th-power divisor) and Pell-2 ($m=2$ closed; $4\mid m$ 7 layers 70 primes **$> 10^{10^{315}}$** 1,258-digit divisor; $6\mid m$ 4 layers 150 primes **$> 10^{10^{672}}$** 2,685-digit divisor; Regime II $m \equiv 2\,(4) \implies 27 \mid V'$), unifying with R38 Family 3 for **100% four-parity closure of $V' = 2^a 3^b Y^2$ past $> 10^{10^{124}}$** in `hmin` Regime II.
- **Round 40 ([`CubePell5MultAndHasseKernelObstructions.lean`](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean), 14,947 lines, 17 theorems)**:
  - **Generic Parametric Pell-$D$ Unified Engine & 100% Four-Parity Unconditional Closure of ALL $V' = 2^a 3^b 5^{2t+1} Y^2$ (ZERO `hmin`, ZERO ABC!)**: Proves generic $O(\log k)$ `pellDPairMod_spec`, completeness, $p \mid D \implies p \mid k$, and unified mod-$p^2$ Lucas LTE (`pellD_complete_and_lte_mod_p_sq`), launching four super-googolplex cascades simultaneously across **both Regime I & Regime II**:
    - **Pell-5** (41 primes): **$> 10^{10^{143}}$** + 569-digit $5^3 P_5^4 \mid \min$;
    - **Pell-10** (37 primes): **$> 10^{10^{141}}$** + 562-digit $5^3 P_{10}^4 \mid \min$;
    - **Pell-15** (39 primes): **$> 10^{10^{144}}$** + 574-digit $5^3 P_{15}^4 \mid \min$;
    - **Pell-30** (38 primes): **$> 10^{10^{147}}$** + 585-digit $5^3 P_{30}^4 \mid \min$;
    - **Unified 4-Parity Theorem** (`cube_regimeI_and_II_all_five_odd_four_parity_super_googolplex`): **ALL** $a, b, t, Y \in \mathbb{N}$ with $V' = 2^a 3^b 5^{2t+1} Y^2$ satisfy $\min(n_1, n_2) > 10^{10^{141}}$ unconditionally in both regimes!
  - **Three Infinite Integral Hasse-Principle Failures + Two Infinite Global-vs-Local Mod-3 Rigidity Families**:
    - Fundamental-unit strong descent unconditionally proves $X^2 \ne (a^2+2) Y^2 + 6$ ($a \ge 4$, killing Regime II $d = 97, 409, 457, \dots$), $X^2 \ne (9b^2+3) Y^2 + 6$ ($b \ge 2$, killing Regime II $d = 193, 433, 769, \dots$), and $X^2 + 2 \ne (4b^2-1) Z^2$ ($b \ge 2$, killing Regime I $e = 323 = 17 \cdot 19, \dots$), accompanied by explicit local solvability certificates.
    - Fundamental-unit descent also proves that every integer solution to $x^2 + 2 = (9c^2+2) z^2$ forces $3 \mid x$, and every solution to $3z^2 = (27c^2-2) x^2 + 2$ forces $3 \mid z$ (even though both allow $3 \nmid x, z$ locally mod 9!), yielding **total closure at ALL heights under `hmin`** of Regime I $e = 9c^2+2$ (killing **$e = 11, 83, \dots$**) and Regime II $d = 27c^2-2$ (killing **$d = 241, \dots$**).
  - **Regime I Pell-2 Residual Branch ($m = 2t$, $t$ odd) & $\Phi_{12}$ 17/18 Annihilation**: Proves 4-factor coprime decomposition $P_{2t} = 2 H_t P_t,\; H_{2t} = (2P_t-1)(2P_t+1)$ with $2, 3 \nmid H_t P_t$ (forcing residual $H_t, P_t$ to be 100% 2-full), universal cyclotomic prime law $p \mid h^4 - h^2 + 1 \implies p \equiv 1 \pmod{12}$ via $(2h^3 - h)^2 + (h^2+1)^2 = (4h^2+1)(h^4-h^2+1)$, unconditional $10 \mid m$ ($> 10^{10^{153}}$, 41 primes, 610-digit divisor) and $14 \mid m$ ($> 10^{10^{167}}$, 41 primes, 666-digit divisor) cascades (pushing residual index to $m \ge 22$), and `hmin` $9 \mid V'$ intersection with R38 cubic residuacity yielding **17/18 annihilation** ($p \equiv 1 \pmod{36} \land 73 \le p$, explicitly killing R38 survivors **$271, 307, 523$**).
  - **Regime I Square-Factor Obstructions & Self-Contained $\mathbb{Z}[i]$ Lebesgue Cubes**: Built-in Gaussian integer UFD proves $y^2 + 1 \ne z^3$ for even $y \ge 1$; shows $w = y^2 \implies 4 \mid y$, $y^2 + 1$ 100% 3-full ($\ne z^2, z^3$), and coprime 3-full split $V'+1 = (y^2 - y + 1)(y^2 + y + 1)$; and $w + 1 = y^2 \implies p \mid V'+1 \to p \equiv 1 \pmod{12}$.

---

## Complete Standalone File Summary (`erdos366_bare/`, Rounds 21, 23–32, 36–40)

| Round | Standalone Bare Lean 4.33.1 File | Core Unconditional Result (Zero `abc`, Zero Mathlib) |
| :---: | :--- | :--- |
| **R21** | [`EffectiveABCErdos366Finiteness.lean`](erdos366_bare/EffectiveABCErdos366Finiteness.lean) | Effective ABC bridge, critical $A B < B_w^2$, odd-index ceiling $16^t < B_w$ |
| **R23** | [`CubeBranch4EisensteinDescent.lean`](erdos366_bare/CubeBranch4EisensteinDescent.lean) | `k = 3` Branch 4 $\mathbb{Z}[\sqrt{-2}]$ descent, Ramanujan–Nagell, $w \ge 10^9$ |
| **R24** | [`CubeBranch4PureCubeElimination.lean`](erdos366_bare/CubeBranch4PureCubeElimination.lean) | Full Ljunggren (1942) & Ljunggren–Baulin (1960), closing $w^2 + w + 1 = y^3$ |
| **R25** | [`CubeBranch4NonCubeObstructions.lean`](erdos366_bare/CubeBranch4NonCubeObstructions.lean) | Branch 4 non-cube zero-minimality $w \ge 10^9$, $\max(n_1,n_2) > 1.6 \times 10^{55}$ |
| **R26** | [`SquareEndpointAndSmallIndexObstructions.lean`](erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean) | All `k = 2` square endpoints ($> 10^{22}$ / $10^{16}$), Euler 1738, Lebesgue 1850, cores $2, 3$ |
| **R27** | [`SmallCoreLe7Obstructions.lean`](erdos366_bare/SmallCoreLe7Obstructions.lean) | `k = 1` cores $5, 6, 7$ ($> 5\text{--}7 \times 10^{16}$, $h = 2$ ideal-free descent, 57 annihilations) |
| **R28** | [`SmallCoreLe15Obstructions.lean`](erdos366_bare/SmallCoreLe15Obstructions.lean) | `k = 1` cores $10\text{--}15$ ($> 10\text{--}15 \times 10^{16}$, $h \in \{1,2,4\}$ & split-2, 74 annihilations) |
| **R29** | [`OddIndexAndCubeAllBranchesObstructions.lean`](erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean) | Global $n > 10^{12}$, Euler FLT $n = 3$, all odd $k \ge 3$ $> 16 \times 10^{36}$, cyclotomic dual-conductor law |
| **R30** | [`CubeAllBranchesCoupledClosures.lean`](erdos366_bare/CubeAllBranchesCoupledClosures.lean) | Complete `k = 3` trichotomy (Regime I $> 16\times 10^{72}$, II $> 432\times 10^{72}$, III dual 6th powers) |
| **R31** | [`SmallCoreLe23Obstructions.lean`](erdos366_bare/SmallCoreLe23Obstructions.lean) | `k = 1` cores $17\text{--}23$ ($> 17\text{--}23 \times 10^{16}$, first $h = 3$ engine $\mathbb{Z}[\omega_{23}]$, 96 annihilations) |
| **R32** | [`SmallCoreLe33Obstructions.lean`](erdos366_bare/SmallCoreLe33Obstructions.lean) | `k = 1` cores $26\text{--}33$ ($> 26\text{--}33 \times 10^{16}$, first $h = 6$ engine, **residual $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$**) |
| **R36** | [`OddIndexK5K7AndGlobal1e14Obstructions.lean`](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean) | **Global $n > 10^{14}$** (198,767 3-fulls), `k = 5` $> 10^{4.809\times 10^{25}}$, `k = 7` Branch-3 $3{,}053 \le d_a d_b$, `hmin` $q$-adic pin |
| **R37** | [`SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean`](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean) | **`k = 5` Regime B $> 10^{10^{1345}}$** (179 primes, 182 cubes), $k \in \{11,13,17,19\} > 10^{149}\text{--}6.87\times 10^{257}$, **lowest frontier $> 10^{18}$** |
| **R38** | [`CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean`](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean) | **`k = 3` Pell-3 $> 10^{10^{1185}} / 10^{10^{593}}$** (125 primes), $\mathbb{Z}[\sqrt{-2}]$ Hasse failure ($x^2+2 \ne 9y^3$), $\mathbb{Z}[\omega]$ exact cubic-res-3 IFF & complementary $7/9$ vs $8/9$ kills |
| **R39** | [`CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean`](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean) | Real UFD $\mathbb{Z}[\sqrt{6}]$ IFF ($7/9$ kill, $197,269,557$), $\mathbb{Z}[\sqrt{-2}]$ multi-prime Hasse failure & $4/9$ kill, **Pell-6 $> 10^{10^{124}}$ & Pell-2 $> 10^{10^{315}} / 10^{10^{672}}$**, `hmin` Regime II $2^a 3^b Y^2$ 100% closed |
| **R40** | [`CubePell5MultAndHasseKernelObstructions.lean`](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean) | **Generic Pell-$D$ ($5/10/15/30$)** 100% unconditional 4-parity closure of $2^a 3^b 5^{2t+1} Y^2 > 10^{10^{141}}$ (ZERO `hmin`), **5 infinite Hasse/mod-3 kernel families** (kills $97,193,323,11,83,241,\dots$), **Pell-2 $10\mid m > 10^{10^{153}}$ & $14\mid m > 10^{10^{167}}$ + $\Phi_{12}$ 17/18 kill ($271,307,523$)**, $\mathbb{Z}[i]$ Lebesgue cubes |

---

## Repository Structure

```text
.
├── README.md                          # English overview, proof walkthrough, honesty boundary & reproduction guide
├── PROOF_ARCHITECTURE.md              # Theorem-by-theorem technical reference & exact line-number index (Rounds 21–40)
├── LICENSE                            # MIT License
├── abc_conjectures/                   # Lean 4.34.1 + Mathlib Lake project (links upstream openai/math)
│   ├── lakefile.toml
│   ├── lean-toolchain                 # leanprover/lean4:v4.34.1
│   ├── lake-manifest.json
│   ├── ClassicalConjecturesFromABC.lean       # Round 33 (Vol I):   5 conjectures (20 theorems, 1,654 lines)
│   ├── ClassicalConjecturesFromABCPart2.lean  # Round 34 (Vol II):  5 conjectures (22 theorems, 2,705 lines)
│   ├── ClassicalConjecturesFromABCPart3.lean  # Round 35 (Vol III): 5 conjectures (30 theorems, 2,521 lines)
│   ├── Erdos366Unconditional.lean             # Round 22: Erdős #366 unconditional finiteness (9 theorems)
│   └── Erdos366Unconditional/BareCore.lean
├── erdos366_bare/                     # 16 standalone Bare Lean 4.33.1 files (zero Mathlib, zero ABC, Rounds 21, 23–32, 36–40)
│   ├── EffectiveABCErdos366Finiteness.lean
│   ├── CubeBranch4EisensteinDescent.lean
│   ├── CubeBranch4PureCubeElimination.lean
│   ├── CubeBranch4NonCubeObstructions.lean
│   ├── SquareEndpointAndSmallIndexObstructions.lean
│   ├── SmallCoreLe7Obstructions.lean
│   ├── SmallCoreLe15Obstructions.lean
│   ├── OddIndexAndCubeAllBranchesObstructions.lean
│   ├── CubeAllBranchesCoupledClosures.lean
│   ├── SmallCoreLe23Obstructions.lean
│   ├── SmallCoreLe33Obstructions.lean
│   ├── OddIndexK5K7AndGlobal1e14Obstructions.lean
│   ├── SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean
│   ├── CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean
│   ├── CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean
│   └── CubePell5MultAndHasseKernelObstructions.lean
├── certs/                             # 19 portable Python + PARI/GP 2.19.1 independent verification scripts
│   ├── classical_conjectures_abc_cert.py
│   ├── classical_conjectures_abc_part2_cert.py
│   ├── classical_conjectures_abc_part3_cert.py
│   ├── odd_index_k5_k7_global_1e14_cert.py
│   ├── round37_super_googolplex_high_odd_1e18_cert.py
│   ├── round38_cube_deep_algebraic_cert.py
│   ├── round39_cube_z6_z2_pell6_pell2_cert.py
│   ├── round40_cube_pell5_hasse_pell2_cert.py
│   └── ... (Rounds 21 & 23–32 cert scripts)
└── proofs/
    └── Erdos366.erdos_366.variants.weaker.lean  # Original open Erdős #366 target (untouched, contains `sorry`)
```

---

## Verification & Reproduction

### 1. Build & Independently Kernel-Verify the Effective-ABC Suite (Lean 4.34.1)

Because `openai/math` is an external multi-gigabyte repository, it is **not** vendored in this repo. Clone it at the exact pinned commit into `abc_conjectures/upstream_oai`:

```bash
cd abc_conjectures
git clone https://github.com/openai/math.git upstream_oai
git -C upstream_oai checkout 25d68c071b4859f800ddbe07a3d51f37830104d2

# Build all four libraries (Lean 4.34.1 via elan / lean-toolchain)
lake build Erdos366Unconditional
lake build ClassicalConjecturesFromABC
lake build ClassicalConjecturesFromABCPart2
lake build ClassicalConjecturesFromABCPart3

# Independent Lean kernel re-verification
lake env leanchecker Erdos366Unconditional
lake env leanchecker ClassicalConjecturesFromABC
lake env leanchecker ClassicalConjecturesFromABCPart2
lake env leanchecker ClassicalConjecturesFromABCPart3
```

Verified reference results (Windows x64, Lean 4.34.1):
- `Erdos366Unconditional`: **EXIT 0** (0 errors, 0 warnings, **9/9** standard axioms).
- `ClassicalConjecturesFromABC` (Vol I): **EXIT 0**, `leanchecker` **EXIT 0** (**20/20** standard axioms).
- `ClassicalConjecturesFromABCPart2` (Vol II): **EXIT 0**, `leanchecker` **EXIT 0** (**22/22** standard axioms).
- `ClassicalConjecturesFromABCPart3` (Vol III): **EXIT 0**, `leanchecker` **EXIT 0** (**30/30** standard axioms).

### 2. Cold-Compile Standalone Bare Lean 4.33.1 Obstruction Files (Zero Mathlib)

Install Lean 4.33.1 and compile any standalone file directly (with empty `LEAN_PATH`):

```bash
lean erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean
lean erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean
lean erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean
lean erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean
lean erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean
```

### 3. Run Independent Python + PARI/GP 2.19.1 Certificates

Ensure `gp` (PARI/GP 2.19+) is on your `PATH` (or set `PARI_GP=/path/to/gp`), then run any certificate script:

```bash
python certs/classical_conjectures_abc_part2_cert.py
python certs/classical_conjectures_abc_part3_cert.py
python certs/odd_index_k5_k7_global_1e14_cert.py
python certs/round37_super_googolplex_high_odd_1e18_cert.py
python certs/round38_cube_deep_algebraic_cert.py
python certs/round39_cube_z6_z2_pell6_pell2_cert.py
python certs/round40_cube_pell5_hasse_pell2_cert.py
```

---

## AI Assistance & Collaboration Disclosure

This research and formalization effort was carried out collaboratively by the repository author with extensive assistance from **Antigravity**, an agentic AI assistant developed by **Google DeepMind**.

Specifically, **Antigravity** assisted with:
- Designing and structuring proof architectures across **Rounds 21–40** (including the polymorphic-`B` pure-`Nat` effective-ABC wrapper, Volumes I–III of classical conjectures, Primorial-GCD exhaustion engines, strict $O(\log k)$ modular Fibonacci and Pell-Lucas matrix LTE super-googolplex cascades, from-scratch Euclidean UFDs $\mathbb{Z}[\omega]$, $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[i]$, and real quadratic $\mathbb{Z}[\sqrt{6}]$, exact cubic-reciprocity IFF bridges, infinite integral Hasse-principle failure & global-vs-local mod-3 rigidity families, and ideal-free class-number $h \in \{1, 2, 3, 4, 6\}$ imaginary quadratic descent engines);
- Writing, debugging, and optimizing Lean 4.34.1 and Bare Lean 4.33.1 proof code to zero errors, zero warnings, and zero custom axioms;
- Authoring 19 portable independent Python + PARI/GP 2.19.1 empirical verification scripts and automated Four-Layer audit pipelines;
- Drafting technical documentation (`README.md` and `PROOF_ARCHITECTURE.md`).

All mathematical claims are backed directly by machine-checked Lean 4 kernels (`lean` / `lake build` / `leanchecker`) and reproducible verification scripts; final research direction, scope choices, and editorial oversight were provided by the human author.
