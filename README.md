# Lean 4 Formalizations of Classical Number-Theoretic Conjectures from Effective ABC & Standalone Elementary Obstructions for Erdős Problem #366

[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1%20%2B%20Mathlib-blue.svg)](abc_conjectures/)
[![Bare Lean 4.33.1](https://img.shields.io/badge/Bare%20Lean-4.33.1%20(Zero%20Mathlib)-blueviolet.svg)](erdos366_bare/)
[![Kernel Verified](https://img.shields.io/badge/leanchecker-EXIT%200%20%7C%200%20sorry%20%7C%200%20warnings-brightgreen.svg)](#verification--reproduction)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

This repository contains two complementary, 100% machine-checked Lean 4 formalization suites—accompanied by independent Python + PARI/GP 2.19.1 verification certificates and bilingual technical reports:

1. **Effective-ABC Conjectures Suite (`abc_conjectures/`, Lean 4.34.1 + Mathlib + `leanchecker`)**:
   Links the unmodified upstream OpenAI effective $abc$ formalization `OAI.NumberTheory.ABC.Effective.log_radical_bound` (`github.com/openai/math`, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`) with self-contained elementary number theory to mechanically verify **29 main theorems** (**0 errors, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, independently re-verified by `lake env leanchecker`**):
   - [**ClassicalConjecturesFromABC.lean**](abc_conjectures/ClassicalConjecturesFromABC.lean) (**20 theorems**):
     1. **Full Erdős–Woods Conjecture (1981)**, **Erdős Problem #850** (`k = 3` finiteness), and **Woods First-Order Definability of Equality** in $(\mathbb{N}, \mid, +1)$.
     2. **Infinitude of Non-Wieferich Primes for Every Base $a \ge 2$** (Wieferich 1909 / Silverman 1988), including the classical base $a = 2$.
     3. **Full Fermat–Catalan Conjecture** ($a^p + b^q = c^r$ with $\gcd(a,b)=1$ and $1/p + 1/q + 1/r < 1$) and **Beal Conjecture Finiteness** (with the critical $(p,q,r)=(3,3,3)$ case closed via Mathlib's `fermatLastTheoremThree`).
     4. **Full Pillai's Conjecture (1931 / 1945)** for every fixed non-zero gap $k$ (both $\mathbb{N}$ and symmetric $\mathbb{Z}$ formulations).
     5. **Full Erdős Problem #393** (exact `FormalConjectures/ErdosProblems/393.lean` `Tendsto erdos393_f atTop atTop`, disproof of `f(n) = 1` infinitely often, and quantitative lower bound $f(n) \ge \frac{1}{10}\ln n$) plus **Generalized Brocard–Ramanujan / Erdős #398 / #936** (finiteness of powerful shifts $n! \pm k$ and $n! \pm k = m^r$ for arbitrary $k \ge 1, r \ge 2$).
   - [**Erdos366Unconditional.lean**](abc_conjectures/Erdos366Unconditional.lean) (**9 theorems**):
     Unconditional finiteness (`Set.Finite`) and reduction to bounded decidability for adjacent 3-full integers, full Erdős Problem #366 `(2-full, 3-full)` pairs, three consecutive powerful integers, and all adjacent $(r, s)$-full pairs with $1/r + 1/s < 1$.

2. **Zero-ABC, Zero-Mathlib Standalone Obstruction Library for Erdős Problem #366 (`erdos366_bare/`, Bare Lean 4.33.1, `import Lean` ONLY)**:
   Eleven self-contained single-file Lean proofs (Rounds 21 & 23–32, **~200,000 lines**, **1,000+ pure-kernel certificates**, **0 errors, 0 warnings, strictly standard axioms**) proving completely unconditional elementary Diophantine, cyclotomic, and imaginary quadratic descent obstructions **without using `abc` or Mathlib**:
   - Global lower bound **$n > 10^{12}$** for consecutive 3-full numbers (exhausting all 41,136 3-full numbers $\le 10^{12}$ via canonical $a^3 b^4 c^5$ parametrization).
   - **Universal odd-index height explosion** $\min(n_1, n_2) > 16 \times 10^{36}$ for **every odd Pell index $k \ge 3$**, plus cyclotomic dual-conductor law $(2q - 1)(2q + 1) \le d_a d_b$ for all odd primes $q \ge 5$.
   - Complete formalization of **Ljunggren (1942)**, **Ljunggren–Baulin (1960)**, **Euler (1738 / 1770) FLT $n = 3$**, and **Lebesgue (1850)**, unconditionally eliminating the `k = 3` Branch-4 pure cube $w^2 + w + 1 = y^3$ and establishing a complete `k = 3` coupled trichotomy ($> 16 \times 10^{72}$ in Regime I, $> 432 \times 10^{72}$ in Regime II).
   - Complete `k = 2` square-endpoint obstructions ($n + 1 = X^2 \implies n > 10^{22}$; $n = X^2 \implies n > 10^{16}$) and `k = 1` small-core obstructions for all squarefree Pell cores $a_0', b_0' \le 33$ via ideal-free imaginary quadratic rings of class numbers $h \in \{1, 2, 3, 4, 6\}$ (`C_2 x C_2`, `C_3`, `C_4`, `C_6`) and **346 cubic reciprocity annihilations**, pushing all residual general `k = 1` cores to **$a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$**.

---

## Strict Academic Honesty & Credit Boundary

We explicitly separate **classical mathematical priority**, **upstream OpenAI proofs**, **our formalization contributions**, and **remaining open problems**:

1. **Classical Mathematical Priority ("$abc \implies$ Conjecture")**:
   The mathematical deductions from the $abc$ conjecture to each of the conjectures in `abc_conjectures/` were already discovered and published in the classical number theory literature:
   - *Erdős–Woods & #850*: Langevin (1993)
   - *Non-Wieferich Primes for All Bases $a \ge 2$*: Silverman (1988, *Journal of Number Theory*)
   - *Fermat–Catalan & Beal Finiteness*: Darmon–Granville (1995), Granville (1998), Tijdeman–Zagier
   - *Pillai's Conjecture*: Classical $abc$ corollary (Granville / Waldschmidt)
   - *Erdős #393*: Florian Luca (2002)
   - *Brocard–Ramanujan (#398) & Powerful Shifts (#936)*: Overholt (1993, *Bull. LMS*), Dabrowski (1996), Luca (2002)
   - *Erdős #366 Finiteness*: Granville (1998), Mollin–Walsh (1986)

2. **Upstream OpenAI Dependency & Prior Releases**:
   - Inside Lean 4.34.1 + `leanchecker`, every theorem in `abc_conjectures/` is 100% unconditional (`[propext, Classical.choice, Quot.sound]`), resting on OpenAI's unmodified `OAI.NumberTheory.ABC.Effective.log_radical_bound` (`openai/math`, Dec 11, 2026). External mathematical community peer review of the upstream effective $abc$ formalization is transparently noted as an upstream premise.
   - Note that `openai/math` (Dec 14, 2026) already published stronger *zero-solution* preprints/formalizations for **Beal's Conjecture** (`BealConjecture.beal_conjecture`) and **Erdős–Mollin–Walsh** (three consecutive powerful numbers). By contrast, `openai/math` does **not** contain formalizations of **Erdős–Woods / #850**, **Silverman Non-Wieferich**, **Fermat–Catalan** (full $1/p+1/q+1/r < 1$), **Pillai**, **Erdős #393**, **Generalized Brocard #398 / #936**, or **Erdős #366**.

3. **What Remains Open**:
   - The original existence question for **Erdős Problem #366 (weaker variant)**—whether there exists *any* positive integer $n$ such that both $n$ and $n + 1$ are 3-full—remains **open**. The target file [`proofs/Erdos366.erdos_366.variants.weaker.lean`](proofs/Erdos366.erdos_366.variants.weaker.lean) is preserved untouched with its `sorry` on line 9.
   - Strong *zero-solution* / *exact solution-set* versions of Erdős #850 ($k = 3$), Brocard's problem ($n! + 1 = m^2$ only at $n \in \{4, 5, 7\}$), and Erdős #366 cannot be resolved solely by current effective $abc$ bounds due to the huge height threshold `3 ^ heightThreshold (1 / 3)`.

---

## Detailed Mathematical Reasoning & Proof Walkthrough

For an exhaustive theorem-by-theorem line index, see [**PROOF_ARCHITECTURE.md**](PROOF_ARCHITECTURE.md). Below is the complete logical chain for every major proof in this repository.

### Part A: Five Classical Conjectures from Effective ABC ([`ClassicalConjecturesFromABC.lean`](abc_conjectures/ClassicalConjecturesFromABC.lean))

#### Section 0 — Pure-`Nat` Effective ABC Packaging & Elementary Primitives

1. **Polymorphic-`B` Packaging (`EffectiveABCPow`, [`L50`](abc_conjectures/ClassicalConjecturesFromABC.lean#L50), [`effective_abc_pow`](abc_conjectures/ClassicalConjecturesFromABC.lean#L176))**:
   Upstream `OAI.NumberTheory.ABC.Effective.log_radical_bound` states that for every $\eta \in (0, 1/2)$ and coprime positive integers $a + b = c$ with $\mathrm{heightThreshold}(\eta) \le \ln c$,
   $$(1 - \eta) \ln c < \ln \mathrm{rad}(abc).$$
   Because $\mathrm{heightThreshold}(\eta)$ is a multi-exponential natural number, exposing $B = 3^{\mathrm{heightThreshold}(p/q)}$ directly inside arithmetic tactics (`omega`, `nlinarith`) causes Lean 4.34.1 to attempt kernel reduction of giant powers. We instead define the polymorphic predicate
   $$\mathrm{EffectiveABCPow}(p, q, B) :\equiv \forall a, b, c > 0,\; a + b = c \land \gcd(a,b) = 1 \land B \le c \implies c^{q-p} < \mathrm{rad}(abc)^q.$$
   Using $1 \le \ln 3$ (from $e < 3$), $3^{\mathrm{heightThreshold}(p/q)} \le c$ implies $\mathrm{heightThreshold}(p/q) \le \ln c$. Multiplying $(1 - p/q)\ln c < \ln \mathrm{rad}(abc)$ by $q$ and exponentiating via strict monotonicity of $\ln$ yields `effective_abc_pow` for all $0 < p,\; 2p < q$. Every internal proof is written polymorphically in an abstract `B`, and instantiated with `effective_abc_pow` only at the outermost public theorem.

2. **Erdős's 1932 Elementary Chebyshev Primorial Bound ([`primorial_le_four_pow`](abc_conjectures/ClassicalConjecturesFromABC.lean#L217))**:
   We prove $\prod_{p \le n} p \le 4^n$ for all $n \in \mathbb{N}$ by strong induction with no analytic prime number theory:
   - Base cases $n \in \{0, 1, 2\}$ hold by `decide`.
   - For even $N \ge 4$, $N$ is composite, so $\prod_{p \le N} p = \prod_{p \le N-1} p \le 4^{N-1} \le 4^N$.
   - For odd $N = 2m + 1 \ge 3$, split primes $\le 2m+1$ into $p \le m+1$ (bounded by $4^{m+1}$ via the induction hypothesis) and $m+1 < p \le 2m+1$. Every prime in $(m+1, 2m+1]$ divides $(2m+1)!$ but divides neither $m!$ nor $(m+1)!$, hence divides $\binom{2m+1}{m} = \frac{(2m+1)!}{m!(m+1)!}$. Since distinct primes are pairwise coprime, their product divides $\binom{2m+1}{m}$. By symmetry $\binom{2m+1}{m} = \binom{2m+1}{m+1}$, we have $2\binom{2m+1}{m} \le \sum_{k=0}^{2m+1}\binom{2m+1}{k} = 2^{2m+1} = 2 \cdot 4^m$, giving $\binom{2m+1}{m} \le 4^m$. Multiplying gives $\prod_{p \le 2m+1} p \le 4^{m+1} \cdot 4^m = 4^{2m+1}$.

3. **Elementary Factorial Lower Bound ([`pow_self_le_factorial_sq`](abc_conjectures/ClassicalConjecturesFromABC.lean#L338))**:
   Pairing factors symmetrically, $(n!)^2 = \prod_{i=1}^n i(n + 1 - i) \ge \prod_{i=1}^n n = n^n$ because $i(n+1-i) - n = (i - 1)(n - i) \ge 0$ for $1 \le i \le n$.

---

#### Conjecture 1 — Full Erdős–Woods Conjecture (1981) & Erdős #850 ([`L511–L548`](abc_conjectures/ClassicalConjecturesFromABC.lean#L511-L548))

- **Boundary elimination ($x = 0$ or $y = 0$)**: If $x = 0$ and $x.\mathrm{primeFactors} = y.\mathrm{primeFactors}$, then $y.\mathrm{primeFactors} = \emptyset$; since $y \ne 0$, we must have $y = 1$. Then $2 \in (y + 1).\mathrm{primeFactors} = (1 + 1).\mathrm{primeFactors}$ while $2 \notin (0 + 1).\mathrm{primeFactors} = \emptyset$, contradiction. Thus any distinct pair matching on $\{0, 1, 2\}$ satisfies $1 \le x, y$.
- **ABC radical trap for `k = 3` (Erdős #850)**: Without loss of generality assume $0 < u < v$ with $(u+j).\mathrm{primeFactors} = (v+j).\mathrm{primeFactors}$ for $j \in \{0, 1, 2\}$. Consider the coprime identity
  $$1 + v(v + 2) = (v + 1)^2.$$
  Let $d = v - u \in (0, v)$. Any prime $p \mid 1 \cdot v(v+2) \cdot (v+1)^2$ divides one of $v$, $v+1$, or $v+2$; by prime-factor matching, $p$ also divides the corresponding $u$, $u+1$, or $u+2$, hence $p \mid (v + j) - (u + j) = d$. Therefore $\mathrm{rad}(1 \cdot v(v+2) \cdot (v+1)^2) \mid d$, which forces $\mathrm{rad}(1 \cdot v(v+2) \cdot (v+1)^2) \le d < v$.
  Applying `EffectiveABCPow 1 3 B` ($\eta = 1/3$) when $(v+1)^2 \ge B$ yields
  $$(v + 1)^4 = \bigl((v+1)^2\bigr)^2 < \mathrm{rad}\bigl(1 \cdot v(v+2) \cdot (v+1)^2\bigr)^3 < v^3,$$
  contradiction. Hence $(v + 1)^2 < B = 3^{\mathrm{heightThreshold}(1/3)}$, immediately proving both `erdos_850_effective_bound` and `erdos_850_finite`.
- **Uniform Erdős–Woods constant $k$**: By Euclid's theorem (`Nat.exists_infinite_primes`), choose a prime $p \ge B + 3$ and set $k := p$. Suppose $x \ne y$ match prime factors on $\{0, 1, \dots, p - 1\}$ with $1 \le u < v$ (where $\{u, v\} = \{x, y\}$). Since they match on $\{0, 1, 2\}$, the #850 bound gives $v < B < p$. Put $i := p - v \in (0, p)$. Then $p \mid v + i = p$, so $p \mid u + i$; yet $0 < u + i = p - (v - u) < p$, impossible! This proves `erdos_woods_conjecture` and Woods's first-order definability of equality `erdos_woods_definability_of_equality`.

---

#### Conjecture 2 — Infinitude of Non-Wieferich Primes for Every Base $a \ge 2$ ([`L552–L804`](abc_conjectures/ClassicalConjecturesFromABC.lean#L552-L804))

Define `IsNonWieferich a p := p.Prime ∧ ¬ (p ∣ a) ∧ ¬ (p ^ 2 ∣ a ^ (p - 1) - 1)`.

- **Exact multiplicity-1 Silverman lifting lemma (`isNonWieferich_of_exact_dvd_pow_sub_one`)**: Suppose $a \ge 2$, $n \ge 1$, $p$ is prime, $p \mid a^n - 1$, and $p^2 \nmid a^n - 1$. Immediately $p \nmid a$. Suppose for contradiction that $p^2 \mid a^{p-1} - 1$. Let $d = \mathrm{orderOf}(a : \mathrm{ZMod}\,p)$. By Fermat's Little Theorem and $a^n \equiv 1 \pmod p$, both $d \mid p - 1$ and $d \mid n$. Write $p - 1 = d q$ (so $0 < q < p$, hence $p \nmid q$) and $a^d = 1 + pk$. By induction in $\mathrm{ZMod}(p^2)$ (`zmod_one_add_mul_pow`),
  $$1 \equiv a^{p-1} = (1 + pk)^q \equiv 1 + qpk \pmod{p^2},$$
  so $p^2 \mid qpk \implies p \mid qk \implies p \mid k \implies p^2 \mid a^d - 1$. Since $d \mid n$, $a^d - 1 \mid a^n - 1$, contradicting $p^2 \nmid a^n - 1$. Thus every prime dividing $a^n - 1$ to exact multiplicity $1$ is non-Wieferich for base $a$.
- **Squarefree/powerful split & ABC contradiction (`non_wieferich_of_abc`)**: Given any bound $M \in \mathbb{N}$, let $P = \prod_{q \le M,\; q\text{ prime}} q$ and set $N = \max(B, (aP)^6) + 1$, so $a^N \ge B$ and $a^N > (aP)^6$. Factor $a^N - 1 = u \cdot v$ where $u$ is the product of all primes with $v_p(a^N - 1) = 1$, and $v = (a^N - 1)/u$ is powerful (every prime dividing $v$ satisfies $p^2 \mid v$, hence $(\mathrm{rad}\,v)^2 \le v$).
  If no non-Wieferich prime exceeds $M$, then every prime $p \mid u$ is non-Wieferich by the lifting lemma, hence $p \le M$, so $u = \mathrm{rad}(u) \mid P$ and $u \le P$. Applying `EffectiveABCPow 1 3 B` ($\eta = 1/3$) to the coprime triple $1 + (a^N - 1) = a^N$:
  $$\mathrm{rad}\bigl(1 \cdot (a^N - 1) \cdot a^N\bigr) \le a \cdot u \cdot \mathrm{rad}(v) \le a P \cdot \mathrm{rad}(v),$$
  squaring gives $\mathrm{rad}(\dots)^2 \le (aP)^2 v \le (aP)^2 a^N$, and cubing against $(a^N)^2 < \mathrm{rad}(\dots)^3$ yields
  $$(a^N)^4 < \mathrm{rad}(\dots)^6 \le (aP)^6 (a^N)^3 \implies a^N < (aP)^6,$$
  contradicting our choice of $N$. This establishes `exists_non_wieferich_prime_gt`, `non_wieferich_primes_infinite`, and `non_wieferich_base2_infinite`.

---

#### Conjecture 3 — Full Fermat–Catalan Conjecture & Beal Conjecture Finiteness ([`L806–L1035`](abc_conjectures/ClassicalConjecturesFromABC.lean#L806-L1035))

- **Hurwitz's sharp $41/42$ inequality (`hurwitz_41_42`)**: For all positive integers $p, q, r$ with $qr + pr + pq < pqr$ (i.e., $1/p + 1/q + 1/r < 1$), sorting $p \le q \le r$ and splitting finite small cases ($p \ge 4$; $p = 3, q \ge 4$; $p = q = 3, r \ge 4$; $p = 2, q \ge 5$; $p = 2, q = 4, r \ge 5$; $p = 2, q = 3, r \ge 7$) proves cleanly in pure `Nat` arithmetic:
  $$42(qr + pr + pq) \le 41 pqr.$$
- **Pure-`Nat` Effective ABC at $\eta = 1/84$ (`fermat_catalan_of_abc`)**: Given coprime $a^p + b^q = c^r$ with $c^r \ge B = 3^{\mathrm{heightThreshold}(1/84)}$, note $\mathrm{rad}(a^p b^q c^r) \le abc$. Applying `EffectiveABCPow 1 84 B` gives $(c^r)^{83} < (abc)^{84}$. Raising both sides to $pqr > 0$ and using $a^p \le c^r,\; b^q \le c^r$:
  $$(c^r)^{83 pqr} < (a^p)^{84 qr}(b^q)^{84 pr}(c^r)^{84 pq} \le (c^r)^{84(qr + pr + pq)} \le (c^r)^{82 pqr} \le (c^r)^{83 pqr},$$
  contradiction! Thus $c^r < B$, immediately proving `fermat_catalan_effective_bound`, `fermat_catalan_conjecture` (finite triples $(a^p, b^q, c^r)$), and `fermat_catalan_tuples_finite` (finite 6-tuples with $a, b, c \ge 2$).
- **Beal finiteness (`beal_conjecture_finiteness`)**: For $a, b, c \ge 2$ and $p, q, r \ge 3$ with $\gcd(a,b) = 1$:
  - The critical boundary $(p, q, r) = (3, 3, 3)$ (where $1/3 + 1/3 + 1/3 = 1$) has **no solutions at all** by Mathlib's `fermatLastTheoremThree` (Euler 1770).
  - Every other $(p, q, r) \ge (3, 3, 3)$ has at least one exponent $\ge 4$, hence $qr + pr + pq < pqr$, landing directly inside `fermat_catalan_tuples_finite`.

---

#### Conjecture 4 — Full Pillai's Conjecture (1931 / 1945) ([`L1037–L1193`](abc_conjectures/ClassicalConjecturesFromABC.lean#L1037-L1193))

Fix any positive gap $k \ge 1$ and any solution $a^x = b^y + k$ with $a, b, x, y \ge 2$:
- **Case $x = y = 2$**: $(a - b)(a + b) = k$ with $a - b \ge 1$ immediately implies $a \le k$, so $a^2 \le k^2$.
- **Case $(x, y) \ne (2, 2)$**: At least one of $x, y$ is $\ge 3$, so $12(x + y) \le 10xy$. Put $g = \gcd(k, b^y) \le k$, and divide through to obtain the coprime triple $A + B' = C$ with $A = k/g,\; B' = b^y/g,\; C = a^x/g$. If $C < B$, then $a^x = gC \le kB$. Otherwise $C \ge B$; applying `EffectiveABCPow 1 12 B` ($\eta = 1/12$) with $\mathrm{rad}(AB'C) \le kab$ gives $C^{11} < (kab)^{12}$, hence $(a^x)^{11} = g^{11} C^{11} < k^{23}(ab)^{12}$. Raising to $xy > 0$ and using $b^y \le a^x$ and $12(x+y) \le 10xy$:
  $$(a^x)^{11 xy} < (k^{23})^{xy} (a^x)^{12 y} (b^y)^{12 x} \le (k^{23})^{xy} (a^x)^{10 xy} \implies a^x < k^{23}.$$
Thus in all cases $a^x \le \max(kB, k^{23}, k^2)$, bounding $(a, b, x, y)$ uniformly and proving `pillai_conjecture` and (by symmetry $k \mapsto -k$) `pillai_conjecture_int`.

---

#### Conjecture 5 — Full Erdős Problem #393 & Generalized Brocard–Ramanujan (#398 / #936) ([`L1195–L1630`](abc_conjectures/ClassicalConjecturesFromABC.lean#L1195-L1630))

- **Erdős #393 (`Erdos393HasWidth`, `erdos393_f`, `erdos393_key_ineq_of_abc`)**:
  Using the exact definition from `FormalConjectures/ErdosProblems/393.lean`, $m = \mathrm{erdos393\_f}(n)$ is the minimal $m \ge 1$ such that $n! = \prod_{i \in s} i$ for some $s \subseteq [a, a + m]$ with $a, a + m \in s$.
  1. Clearly $|s| \le m + 1$, so $n! \le (a + m)^{m+1}$.
  2. Put $g = \gcd(a, m) \le m$ and reduce $a + m = (a + m)$ to the coprime triple $A + B' = C$ ($A = a/g,\; B' = m/g,\; C = (a + m)/g$).
  3. Since $a \mid n!$ and $a + m \mid n!$, every prime dividing $AC$ is $\le n$. By our Chebyshev primorial theorem `primorial_le_four_pow`, $\mathrm{rad}(AC) \le 4^n$, hence $\mathrm{rad}(AB'C) \le m \cdot 4^n$.
  4. Applying `EffectiveABCPow 1 3 B` ($\eta = 1/3$) gives $C^2 \le B^2 m^3 \cdot 64^n$ uniformly (covering both $C < B$ and $C \ge B$).
  5. Combining with `pow_self_le_factorial_sq` ($n^n \le (n!)^2$) produces the **master pure-`Nat` inequality**:
     $$n^n \le (B^2 m^5)^{m+1} \cdot (64^{m+1})^n.$$
  6. From this single inequality we deduce all three theorems in `erdos393_all_of_abc`:
     - **`erdos_393`**: For any $M$, if $m \le M$ then $n^n \le K^n$ with $K = (B^2(M+1)^5)^{M+1} 64^{M+1}$, impossible for $n > K$; hence `Tendsto erdos393_f atTop atTop`.
     - **`erdos_393_not_infinitely_often_one`**: Direct corollary of divergence (disproving `Erdos393.variants.infinitely_often_one`).
     - **`erdos_393_quantitative_log_lower_bound`**: Taking real logarithms gives $n \ln n \le (m + 1)(2\ln B + 5\ln m + n \ln 64)$. Since $(2\ln B + 5\ln n)/n \to 0$ (`Real.tendsto_pow_log_div_mul_add_atTop`) and $\ln 64 = 6\ln 2 < 4.5$ (`Real.log_two_lt_d9`), for sufficiently large $n$ ($\ln n \ge 20$), assuming $m < \frac{1}{10}\ln n$ yields $m + 1 \le \frac{3}{20}\ln n$ and $2\ln B + 5\ln m + n\ln 64 \le 5n$, giving the contradiction $n\ln n \le \frac{3}{4} n\ln n$.
- **Generalized Brocard–Ramanujan & Powerful Shifts (`generalized_brocard_powerful_finiteness`, `brocard_ramanujan_generalized_finiteness`)**:
  For any fixed $k \ge 1$, if $n! + k$ is powerful, dividing $n! + k$ by $g = \gcd(n!, k) \le k$ gives coprime $A + B' = C$ with $\mathrm{rad}(A) \le 4^n$, $\mathrm{rad}(B') \le k$, and $(\mathrm{rad}\,C)^2 \le (\mathrm{rad}(n!+k))^2 \le n! + k$. Effective ABC at $\eta = 1/3$ yields $(n!+k)^4 < k^{10} 4096^n (n!+k)^3 \implies n! + k < k^{10} 4096^n$, contradicting $n^n \le (n!)^2$ once $n > k^{20} \cdot 4096^2$. The subtraction case $(n!) - k$ is completely symmetric, and every perfect power $m^r$ ($r \ge 2$) is powerful, immediately giving finiteness of $n! \pm k = m^r$ for all $k \ge 1, r \ge 2$.

---

### Part B: Zero-ABC, Zero-Mathlib Standalone Obstructions for Erdős Problem #366 ([`erdos366_bare/`](erdos366_bare/))

Independent of $abc$ and Mathlib (using only Lean 4.33.1 core `import Lean`), Rounds 21 & 23–32 attack consecutive 3-full numbers $(n, n+1)$ via the canonical Pell parametrization $a_0' X^2 - b_0' Y^2 = \pm 1$ with squarefree coprime core $(a_0', b_0')$ and odd/even fundamental unit exponent $k$:

| Round | Standalone Bare Lean 4.33.1 File | Core Unconditional Result (Zero `abc`, Zero Mathlib) |
| :---: | :--- | :--- |
| **R21** | [`EffectiveABCErdos366Finiteness.lean`](erdos366_bare/EffectiveABCErdos366Finiteness.lean) | Effective ABC bridge, critical $A B < B_w^2$, odd-index ceiling $16^t < B_w$ |
| **R23** | [`CubeBranch4EisensteinDescent.lean`](erdos366_bare/CubeBranch4EisensteinDescent.lean) | `k = 3` Branch 4 $\mathbb{Z}[\sqrt{-2}]$ descent, Ramanujan–Nagell, $w \ge 10^9$ |
| **R24** | [`CubeBranch4PureCubeElimination.lean`](erdos366_bare/CubeBranch4PureCubeElimination.lean) | Full Ljunggren (1942) & Ljunggren–Baulin (1960), unconditionally closing $w^2 + w + 1 = y^3$ |
| **R25** | [`CubeBranch4NonCubeObstructions.lean`](erdos366_bare/CubeBranch4NonCubeObstructions.lean) | Branch 4 non-cube zero-minimality $w \ge 10^9$, $\max(n_1,n_2) > 1.6 \times 10^{55}$, four-state classification |
| **R26** | [`SquareEndpointAndSmallIndexObstructions.lean`](erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean) | All `k = 2` square endpoints ($n > 10^{22}$ / $10^{16}$), Euler 1738, Lebesgue 1850, `k = 1` cores $2, 3$ |
| **R27** | [`SmallCoreLe7Obstructions.lean`](erdos366_bare/SmallCoreLe7Obstructions.lean) | `k = 1` cores $5, 6, 7$ ($> 5\text{--}7 \times 10^{16}$, $h = 2$ ideal-free descent, 57 annihilations) |
| **R28** | [`SmallCoreLe15Obstructions.lean`](erdos366_bare/SmallCoreLe15Obstructions.lean) | `k = 1` cores $10, 11, 13, 14, 15$ ($> 10\text{--}15 \times 10^{16}$, $h \in \{1,2,4\}$ & split-2, 74 annihilations) |
| **R29** | [`OddIndexAndCubeAllBranchesObstructions.lean`](erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean) | **Global $n > 10^{12}$** (all 41,136 3-full $\le 10^{12}$), Euler FLT $n = 3$, **all odd $k \ge 3$ $> 16 \times 10^{36}$**, cyclotomic dual-conductor law |
| **R30** | [`CubeAllBranchesCoupledClosures.lean`](erdos366_bare/CubeAllBranchesCoupledClosures.lean) | Complete `k = 3` trichotomy (**Regime I $> 16 \times 10^{72}$**, **Regime II $> 432 \times 10^{72}$**, Regime III dual 6th powers), Mordell & infinite Thue–Mahler families |
| **R31** | [`SmallCoreLe23Obstructions.lean`](erdos366_bare/SmallCoreLe23Obstructions.lean) | `k = 1` cores $17, 19, 21, 22, 23$ ($> 17\text{--}23 \times 10^{16}$, first **class-number 3** engine $\mathbb{Z}[\omega_{23}]$, 96 annihilations) |
| **R32** | [`SmallCoreLe33Obstructions.lean`](erdos366_bare/SmallCoreLe33Obstructions.lean) | `k = 1` cores $26, 29, 30, 31, 33$ ($> 26\text{--}33 \times 10^{16}$, first **class-number 6** engine $\mathbb{Z}[\sqrt{-26}], \mathbb{Z}[\sqrt{-29}]$, 119 annihilations, **residual cores $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$**) |

---

## Repository Structure

```text
.
├── README.md                          # English overview, proof walkthrough, honesty boundary & reproduction guide
├── PROOF_ARCHITECTURE.md              # Theorem-by-theorem technical reference & exact line-number index
├── LICENSE                            # MIT License
├── abc_conjectures/                   # Lean 4.34.1 + Mathlib Lake project (links upstream openai/math)
│   ├── lakefile.toml
│   ├── lean-toolchain                 # leanprover/lean4:v4.34.1
│   ├── lake-manifest.json
│   ├── ClassicalConjecturesFromABC.lean   # Round 33: 5 classical conjectures (20 theorems, 1,654 lines)
│   ├── Erdos366Unconditional.lean         # Round 22: Erdős #366 unconditional finiteness (9 theorems)
│   └── Erdos366Unconditional/BareCore.lean
├── erdos366_bare/                     # Standalone Bare Lean 4.33.1 files (zero Mathlib, zero ABC, Rounds 21 & 23–32)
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
│   └── SmallCoreLe33Obstructions.lean
├── certs/                             # Independent Python + PARI/GP 2.19.1 empirical/certificate scripts
│   ├── classical_conjectures_abc_cert.py
│   └── ... (Rounds 21 & 23–32 cert scripts)
├── proofs/
│   └── Erdos366.erdos_366.variants.weaker.lean  # Original open Erdős #366 target (untouched, contains `sorry`)
└── docs/zh/                           # Detailed Chinese technical reports & Master Index (Rounds 21–33)
```

---

## Verification & Reproduction

### 1. Build & Independently Kernel-Verify the Effective-ABC Suite (Lean 4.34.1)

Because `openai/math` is an external multi-gigabyte repository, it is **not** vendored in this repo. Clone it at the exact pinned commit into `abc_conjectures/upstream_oai`:

```bash
cd abc_conjectures
git clone https://github.com/openai/math.git upstream_oai
git -C upstream_oai checkout 25d68c071b4859f800ddbe07a3d51f37830104d2

# Build both libraries (Lean 4.34.1 via elan / lean-toolchain)
lake build Erdos366Unconditional
lake build ClassicalConjecturesFromABC

# Independent Lean kernel re-verification
lake env leanchecker Erdos366Unconditional
lake env leanchecker ClassicalConjecturesFromABC
```

Verified reference results (Windows x64, Lean 4.34.1):
- `lake build ClassicalConjecturesFromABC`: **EXIT 0**, 9,495 jobs, 0 errors, 0 warnings, all **20/20** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- `lake env leanchecker ClassicalConjecturesFromABC`: **EXIT 0** (`00:02:12.68`).
- `lake build Erdos366Unconditional`: **EXIT 0**, 9,496 jobs, 0 errors, 0 warnings, all **9/9** `#print axioms` strictly standard axioms.

### 2. Cold-Compile Standalone Bare Lean 4.33.1 Obstruction Files (Zero Mathlib)

Install Lean 4.33.1 and compile any standalone file directly:

```bash
lean erdos366_bare/CubeBranch4PureCubeElimination.lean
lean erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean
lean erdos366_bare/CubeAllBranchesCoupledClosures.lean
lean erdos366_bare/SmallCoreLe33Obstructions.lean
```

### 3. Run Independent Python + PARI/GP 2.19.1 Certificates

Ensure `gp` (PARI/GP 2.19+) is on your `PATH` (or set `PARI_GP=/path/to/gp`), then run:

```bash
python certs/classical_conjectures_abc_cert.py
python certs/small_core_le33_obstructions_cert.py
```

---

## AI Assistance & Collaboration Disclosure

This research and formalization effort was carried out collaboratively by the repository author with extensive assistance from **Antigravity**, an agentic AI assistant developed by **Google DeepMind**.

Specifically, **Antigravity** assisted with:
- Designing and structuring proof architectures across Rounds 21–33 (including the polymorphic-`B` pure-`Nat` effective-ABC wrapper, Erdős 1932 primorial formalization, Silverman $\mathbb{Z}/p^2\mathbb{Z}$ lifting, Hurwitz $41/42$ + `fermatLastTheoremThree` Beal closure, ideal-free class-number $h \in \{1,2,3,4,6\}$ imaginary quadratic descent engines, and pure-kernel computational certificates);
- Writing, debugging, and optimizing Lean 4.34.1 and Bare Lean 4.33.1 proof code to zero errors, zero warnings, and zero custom axioms;
- Authoring independent Python + PARI/GP 2.19.1 empirical verification scripts and automated Four-Layer audit pipelines;
- Drafting bilingual technical documentation (English `README.md` / `PROOF_ARCHITECTURE.md` and Chinese round reports).

All mathematical claims are backed directly by machine-checked Lean 4 kernels (`lean` / `lake build` / `leanchecker`) and reproducible verification scripts; final direction, scope choices, and editorial oversight were provided by the human author.
