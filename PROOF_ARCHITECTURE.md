# Proof Architecture & Theorem Reference

This document gives an exact, line-indexed engineering reference for all formally verified theorems in this repository, separating the **Lean 4.34.1 Effective-ABC Suite** (`abc_conjectures/`) from the **Zero-ABC, Zero-Mathlib Bare Lean 4.33.1 Suite** (`erdos366_bare/`).

---

## 1. `abc_conjectures/ClassicalConjecturesFromABC.lean` (Round 33 — 20 Public Theorems)

- **Toolchain**: Lean `4.34.1` + Mathlib (`rev = d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Upstream Import**: `import OAI.NumberTheory.ABC.Effective.Main` (`openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2`)
- **Build & Audit**: `lake build ClassicalConjecturesFromABC` (`EXIT=0`, 9,495 jobs, 0 errors, 0 warnings); `lake env leanchecker ClassicalConjecturesFromABC` (`EXIT=0`); **0** occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `set_option`; **20/20** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

| # | Theorem | Line | Statement Summary | Key Proof Ingredients |
| :-: | :--- | :-: | :--- | :--- |
| 1 | `effective_abc_pow` | [L176](abc_conjectures/ClassicalConjecturesFromABC.lean#L176) | $\forall 0 < p,\; 2p < q:\; \mathrm{EffectiveABCPow}(p, q, 3^{\mathrm{ht}(p/q)})$ | `log_radical_bound`, $1 \le \ln 3$, `Real.log_lt_log_iff` |
| 2 | `primorial_le_four_pow` | [L217](abc_conjectures/ClassicalConjecturesFromABC.lean#L217) | $\forall n:\; \prod_{p \le n} p \le 4^n$ | Erdős (1932) strong induction via $\binom{2m+1}{m} \le 4^m$ |
| 3 | `erdos_850_effective_bound` | [L511](abc_conjectures/ClassicalConjecturesFromABC.lean#L511) | Distinct $k=3$ matching pairs satisfy $1 \le x,y$ and $(\max(x,y)+1)^2 < 3^{\mathrm{ht}(1/3)}$ | $1 + v(v+2) = (v+1)^2$, $\mathrm{rad} \mid (v - u) < v$, ABC $\eta = 1/3$ |
| 4 | `erdos_850_finite` | [L520](abc_conjectures/ClassicalConjecturesFromABC.lean#L520) | Set of distinct `k = 3` Erdős–Woods pairs is `Set.Finite` | Product finiteness `< B` from #3 |
| 5 | `erdos_woods_conjecture` | [L530](abc_conjectures/ClassicalConjecturesFromABC.lean#L530) | $\exists k \ge 1,\; \forall x, y \in \mathbb{N}$ matching on $[0,k) \implies x = y$ | Pick prime $p \ge B + 3$, set $k = p$, $i = p - v \implies p \mid u + i \in (0,p)$ |
| 6 | `erdos_woods_definability_of_equality` | [L538](abc_conjectures/ClassicalConjecturesFromABC.lean#L538) | First-order definability of `x = y` from `(∣, +1)` on $\mathbb{N}_{>0}$ | Immediate corollary of #5 via `Nat.mem_primeFactors` |
| 7 | `exists_non_wieferich_prime_gt` | [L785](abc_conjectures/ClassicalConjecturesFromABC.lean#L785) | $\forall a \ge 2, M:\; \exists p > M,\; \mathrm{IsNonWieferich}(a, p)$ | $a^N - 1 = uv$, $\mathrm{ZMod}(p^2)$ lifting, ABC $\eta = 1/3$ on $(1, a^N-1, a^N)$ |
| 8 | `non_wieferich_primes_infinite` | [L791](abc_conjectures/ClassicalConjecturesFromABC.lean#L791) | $\forall a \ge 2:\; \{p \mid \mathrm{IsNonWieferich}(a, p)\}.\mathrm{Infinite}$ | `Set.infinite_of_forall_exists_gt` + #7 |
| 9 | `non_wieferich_base2_infinite` | [L799](abc_conjectures/ClassicalConjecturesFromABC.lean#L799) | Infinitely many odd primes $p$ with $p^2 \nmid 2^{p-1} - 1$ | Specialization of #8 at $a = 2$ |
| 10 | `fermat_catalan_effective_bound` | [L965](abc_conjectures/ClassicalConjecturesFromABC.lean#L965) | Coprime $a^p + b^q = c^r$ ($1/p+1/q+1/r < 1$) $\implies c^r < 3^{\mathrm{ht}(1/84)}$ | Hurwitz `42(qr+pr+pq) ≤ 41pqr`, ABC $\eta = 1/84$, raise to $pqr$ |
| 11 | `fermat_catalan_conjecture` | [L976](abc_conjectures/ClassicalConjecturesFromABC.lean#L976) | Set of coprime power triples $(a^p, b^q, c^r)$ is `Set.Finite` | Bounded in `[0, B)^3` from #10 |
| 12 | `fermat_catalan_tuples_finite` | [L985](abc_conjectures/ClassicalConjecturesFromABC.lean#L985) | Set of non-trivial 6-tuples $(a,b,c,p,q,r)$ ($a,b,c \ge 2$) is `Set.Finite` | $a,b,c \le c^r < B$ and $p,q,r < 2^{\cdot} \le c^r < B$ |
| 13 | `beal_conjecture_finiteness` | [L997](abc_conjectures/ClassicalConjecturesFromABC.lean#L997) | Coprime $a^p + b^q = c^r$ ($a,b,c \ge 2,\; p,q,r \ge 3$) is `Set.Finite` | $(3,3,3)$ closed by Mathlib `fermatLastTheoremThree`; rest $\subset$ #12 |
| 14 | `pillai_conjecture` | [L1163](abc_conjectures/ClassicalConjecturesFromABC.lean#L1163) | $\forall k > 0:\; \{(a,b,x,y) \ge 2 \mid a^x = b^y + k\}.\mathrm{Finite}$ | $x=y=2 \implies a \le k$; else `12(x+y) ≤ 10xy`, gcd-reduce, ABC $\eta = 1/12$ |
| 15 | `pillai_conjecture_int` | [L1172](abc_conjectures/ClassicalConjecturesFromABC.lean#L1172) | $\forall k \in \mathbb{Z} \setminus \{0\}:\; \{(a,b,x,y) \ge 2 \mid a^x - b^y = k\}.\mathrm{Finite}$ | Sign split + coordinate swap into #14 |
| 16 | `erdos_393` | [L1412](abc_conjectures/ClassicalConjecturesFromABC.lean#L1412) | `Tendsto erdos393_f atTop atTop` (exact `FormalConjectures` statement) | Master ineq $n^n \le (B^2 m^5)^{m+1} (64^{m+1})^n$ via #2, `pow_self_le_factorial_sq`, ABC $\eta = 1/3$ |
| 17 | `erdos_393_not_infinitely_often_one` | [L1418](abc_conjectures/ClassicalConjecturesFromABC.lean#L1418) | `¬ ({n | erdos393_f n = 1}).Infinite` | Immediate from #16 |
| 18 | `erdos_393_quantitative_log_lower_bound` | [L1424](abc_conjectures/ClassicalConjecturesFromABC.lean#L1424) | `∀ᶠ n in atTop, (1 / 10 : ℝ) * Real.log n ≤ erdos393_f n` | Real logs + `Real.tendsto_pow_log_div_mul_add_atTop` + `Real.log_two_lt_d9` |
| 19 | `generalized_brocard_powerful_finiteness` | [L1593](abc_conjectures/ClassicalConjecturesFromABC.lean#L1593) | $\forall k > 0$, both $n! + k$ and $(n!) - k$ are powerful for finitely many $n$ | `radical_sq_le_of_powerful`, #2, ABC $\eta = 1/3 \implies n! < k^{10} 4096^n$ |
| 20 | `brocard_ramanujan_generalized_finiteness` | [L1601](abc_conjectures/ClassicalConjecturesFromABC.lean#L1601) | $\forall k > 0, r \ge 2$, both $n! \pm k = m^r$ have finitely many $(n, m)$ | Every $r$-th power ($r \ge 2$) is powerful; fiber finiteness over #19 |

---

## 2. `abc_conjectures/Erdos366Unconditional.lean` (Round 22 — 9 Public Theorems)

Links `OAI.NumberTheory.ABC.Effective.log_radical_bound` with the zero-warning `Erdos366Unconditional/BareCore.lean` engine (adapted from Round 21 with all Lean 4.34.1 `if_pos`/`if_neg` deprecations cleaned to `ite_eq_left`/`ite_eq_right`):

- `erdos366_weaker_unconditional_finiteness` ([L240](abc_conjectures/Erdos366Unconditional.lean#L240)): The set of positive integers $n$ such that both $n$ and $n+1$ are 3-full is `Set.Finite`, with explicit effective upper bound $n + 1 < 3^{\mathrm{oaiHeightThresholdNat}(1,3)}$.
- `erdos366_full_twofull_threefull_unconditional_finiteness`: The full Erdős #366 `(2-full, 3-full)` adjacent set is `Set.Finite`.
- `three_consecutive_powerful_unconditional_finiteness` ([L279](abc_conjectures/Erdos366Unconditional.lean#L279)): The set of three consecutive powerful numbers $(n, n+1, n+2)$ is `Set.Finite`.
- General $(r, s)$-full adjacent finiteness for all $1/r + 1/s < 1$, plus bounded decidability reduction of the weaker Erdős #366 statement.

---

## 3. `erdos366_bare/` (Rounds 21 & 23–32 — Zero-ABC, Zero-Mathlib Bare Lean 4.33.1)

Every file in `erdos366_bare/` imports **only** `import Lean` (no Mathlib, no `OAI`, no `sorry`, no `native_decide`, zero warnings, strictly standard axioms).

### 3.1 Core Structural Parametrization

Any consecutive 3-full witness $(n, n + 1)$ reduces via Pell's equation to a normalized coprime squarefree core $(a_0', b_0')$ (`Squarefree (a0' * b0')`) and a fundamental unit exponent $k \ge 1$. Our standalone library systematically attacks every regime of $(k, a_0', b_0')$:

1. **Global Unconditional Bound ($n > 10^{12}$, Round 29)**:
   Using canonical representation $M = a^3 b^4 c^5$ (with $b, c$ squarefree and coprime), every 3-full integer $\le 10^{12}$ is enumerated and verified by 110 pure-kernel certificates in [`OddIndexAndCubeAllBranchesObstructions.lean`](erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean) (`global_adjacent_threefull_gt_1e12` at [L18033](erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18033)), proving no adjacent 3-full pair exists with $n \le 10^{12}$.

2. **All Odd Indices $k \ge 3$ (Rounds 29–30)**:
   - Universal height explosion $\min(n_1, n_2) > 16 \times 10^{36}$ for *every* odd $k \ge 3$ (prime or composite), with sharper bounds for $5 \mid k$ ($> 256 \times 10^{60}$), $7 \mid k$ ($> 4096 \times 10^{84}$), $11 \mid k$ ($> 10^{105}$), and $13 \mid k$ ($> 10^{124}$).
   - Universal cyclotomic dual-conductor quadratic lower bound $(2q - 1)(2q + 1) \le d_a d_b$ for every odd prime $q \ge 5$ dividing $k$.
   - Complete **`k = 3` coupled trichotomy** in [`CubeAllBranchesCoupledClosures.lean`](erdos366_bare/CubeAllBranchesCoupledClosures.lean) (`round30_cube_all_branches_master_trichotomy` at [L19164](erdos366_bare/CubeAllBranchesCoupledClosures.lean#L19164)):
     - **Regime I** ($4V' + 1 = x^2$, covering Branch 4 and its Branch 1b twin): $w > 10^{12}$, $\min(n_1, n_2) > 16 \times 10^{72}$, and $4V' + 3 \ne y^3$ (closing the Branch 4 pure cube via **Ljunggren 1942** & **Ljunggren–Baulin 1960** in [`CubeBranch4PureCubeElimination.lean`](erdos366_bare/CubeBranch4PureCubeElimination.lean)).
     - **Regime II** ($4V' + 3 = 3z^2$): $u > 10^{12}$, $\min(n_1, n_2) > 432 \times 10^{72}$, $V' + 1 \ne y^3$, Euler FLT $n = 3$, and quadratic reciprocity modulo 24 ($p \mid 3z^2 - 2 \implies p \bmod 24 \in \{1, 5, 19, 23\}$).
     - **Regime III** (generic non-square): $\min(n_1, n_2) > 16 \times 10^{36}$, dual 6th-power divisibility $p_a^6 \mid n_1,\; p_b^6 \mid n_2$, and dual-conductor product $d_a d_b \ge 35$ ($\ge 77$ on Branch 1b).

3. **All Even Indices `k = 2` (Round 26)**:
   [`SquareEndpointAndSmallIndexObstructions.lean`](erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean) establishes $n + 1 = X^2 \implies n > 10^{22}$ (odd $X$: $> 4 \times 10^{22}$, Euler 1738 non-cube) and $n = X^2 \implies n > 10^{16}$ (Lebesgue 1850 + $\mathbb{Z}[i]$ reciprocity annihilations).

4. **Small Squarefree Pell Cores `k = 1`, $a_0', b_0' \le 33$ (Rounds 26–28, 31–32)**:
   Across five successive rounds, we built **ideal-free pure-integer imaginary quadratic descent engines** for class numbers $h = 1, 2, 3, 4, 6$ (including cyclic $C_3$ in $\mathbb{Z}[\frac{1+\sqrt{-23}}{2}], \mathbb{Z}[\frac{1+\sqrt{-31}}{2}]$, Klein four-group $C_2 \times C_2$ in $\mathbb{Z}[\sqrt{-21}], \mathbb{Z}[\sqrt{-30}], \mathbb{Z}[\sqrt{-33}]$, cyclic $C_4$ in $\mathbb{Z}[\sqrt{-14}], \mathbb{Z}[\sqrt{-17}]$, and **class-number 6** in $\mathbb{Z}[\sqrt{-26}], \mathbb{Z}[\sqrt{-29}]$) combined with **346 global cubic-reciprocity / class-group annihilations**, pushing every core $c \in \{2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26,29,30,31,33\}$ past $c \times 10^{16}$ (with $2X^2 \pm 1$ past $2 \times 10^{14}$) and forcing every remaining general `k = 1` core to satisfy
   $$a_0', b_0' \ge 34, \qquad a_0' b_0' \ge 1{,}190$$
   ([`SmallCoreLe33Obstructions.lean`](erdos366_bare/SmallCoreLe33Obstructions.lean), `round32_small_core_le33_master` at [L20187](erdos366_bare/SmallCoreLe33Obstructions.lean#L20187)).
