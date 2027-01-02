# Proof Architecture & Theorem Reference (Rounds 21–40)

This document gives an exact, line-indexed engineering reference for all formally verified public theorems in this repository, separating the **Lean 4.34.1 Effective-ABC Suite** (`abc_conjectures/`, 81 public theorems across 4 files) from the **Zero-ABC, Zero-Mathlib Bare Lean 4.33.1 Suite** (`erdos366_bare/`, 16 standalone files).

---

## 1. `abc_conjectures/ClassicalConjecturesFromABC.lean` (Volume I — Round 33, 20 Public Theorems)

- **Toolchain**: Lean `4.34.1` + Mathlib (`rev = d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Upstream Import**: `import OAI.NumberTheory.ABC.Effective.Main` (`openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2`)
- **Build & Audit**: `lake build ClassicalConjecturesFromABC` (`EXIT=0`, 0 errors, 0 warnings); `lake env leanchecker ClassicalConjecturesFromABC` (`EXIT=0`); **20/20** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

| # | Theorem | Line | Statement Summary |
| :-: | :--- | :-: | :--- |
| 1 | `effective_abc_pow` | [L176](abc_conjectures/ClassicalConjecturesFromABC.lean#L176) | $\forall 0 < p,\; 2p < q:\; \mathrm{EffectiveABCPow}(p, q, 3^{\mathrm{ht}(p/q)})$ |
| 2 | `primorial_le_four_pow` | [L217](abc_conjectures/ClassicalConjecturesFromABC.lean#L217) | $\forall n:\; \prod_{p \le n} p \le 4^n$ (Erdős 1932) |
| 3 | `erdos_850_effective_bound` | [L511](abc_conjectures/ClassicalConjecturesFromABC.lean#L511) | Distinct `k = 3` matching pairs satisfy $(\max(x,y)+1)^2 < 3^{\mathrm{ht}(1/3)}$ |
| 4 | `erdos_850_finite` | [L520](abc_conjectures/ClassicalConjecturesFromABC.lean#L520) | Set of distinct `k = 3` Erdős–Woods pairs is `Set.Finite` |
| 5 | `erdos_woods_conjecture` | [L530](abc_conjectures/ClassicalConjecturesFromABC.lean#L530) | $\exists k \ge 1,\; \forall x, y$ matching on $[0, k) \implies x = y$ |
| 6 | `erdos_woods_definability_of_equality` | [L538](abc_conjectures/ClassicalConjecturesFromABC.lean#L538) | First-order definability of `=` from `(∣, +1)` on $\mathbb{N}_{>0}$ |
| 7 | `exists_non_wieferich_prime_gt` | [L785](abc_conjectures/ClassicalConjecturesFromABC.lean#L785) | $\forall a \ge 2, M:\; \exists p > M,\; \mathrm{IsNonWieferich}(a, p)$ |
| 8 | `non_wieferich_primes_infinite` | [L791](abc_conjectures/ClassicalConjecturesFromABC.lean#L791) | $\forall a \ge 2:\; \{p \mid \mathrm{IsNonWieferich}(a, p)\}.\mathrm{Infinite}$ |
| 9 | `non_wieferich_base2_infinite` | [L799](abc_conjectures/ClassicalConjecturesFromABC.lean#L799) | Infinitely many odd primes $p$ with $p^2 \nmid 2^{p-1} - 1$ |
| 10 | `fermat_catalan_effective_bound` | [L965](abc_conjectures/ClassicalConjecturesFromABC.lean#L965) | Coprime $a^p + b^q = c^r$ ($1/p+1/q+1/r < 1$) $\implies c^r < 3^{\mathrm{ht}(1/84)}$ |
| 11 | `fermat_catalan_conjecture` | [L976](abc_conjectures/ClassicalConjecturesFromABC.lean#L976) | Set of coprime power triples $(a^p, b^q, c^r)$ is `Set.Finite` |
| 12 | `fermat_catalan_tuples_finite` | [L985](abc_conjectures/ClassicalConjecturesFromABC.lean#L985) | Set of non-trivial 6-tuples $(a,b,c,p,q,r)$ ($a,b,c \ge 2$) is `Set.Finite` |
| 13 | `beal_conjecture_finiteness` | [L997](abc_conjectures/ClassicalConjecturesFromABC.lean#L997) | Coprime $a^p + b^q = c^r$ ($a,b,c \ge 2,\; p,q,r \ge 3$) is `Set.Finite` |
| 14 | `pillai_conjecture` | [L1163](abc_conjectures/ClassicalConjecturesFromABC.lean#L1163) | $\forall k > 0:\; \{(a,b,x,y) \ge 2 \mid a^x = b^y + k\}.\mathrm{Finite}$ |
| 15 | `pillai_conjecture_int` | [L1172](abc_conjectures/ClassicalConjecturesFromABC.lean#L1172) | $\forall k \in \mathbb{Z} \setminus \{0\}:\; \{(a,b,x,y) \ge 2 \mid a^x - b^y = k\}.\mathrm{Finite}$ |
| 16 | `erdos_393` | [L1412](abc_conjectures/ClassicalConjecturesFromABC.lean#L1412) | `Tendsto erdos393_f atTop atTop` |
| 17 | `erdos_393_not_infinitely_often_one` | [L1418](abc_conjectures/ClassicalConjecturesFromABC.lean#L1418) | `¬ ({n | erdos393_f n = 1}).Infinite` |
| 18 | `erdos_393_quantitative_log_lower_bound` | [L1424](abc_conjectures/ClassicalConjecturesFromABC.lean#L1424) | `∀ᶠ n in atTop, (1 / 10 : ℝ) * Real.log n ≤ erdos393_f n` |
| 19 | `generalized_brocard_powerful_finiteness` | [L1593](abc_conjectures/ClassicalConjecturesFromABC.lean#L1593) | $\forall k > 0$, $n! \pm k$ powerful for finitely many $n$ |
| 20 | `brocard_ramanujan_generalized_finiteness` | [L1601](abc_conjectures/ClassicalConjecturesFromABC.lean#L1601) | $\forall k > 0, r \ge 2$, $n! \pm k = m^r$ has finitely many $(n, m)$ |

---

## 2. `abc_conjectures/ClassicalConjecturesFromABCPart2.lean` (Volume II — Round 34, 22 Public Theorems)

- **Build & Audit**: `lake build ClassicalConjecturesFromABCPart2` (`EXIT=0`, 0 errors, 0 warnings); `lake env leanchecker ClassicalConjecturesFromABCPart2` (`EXIT=0`); **22/22** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

| # | Theorem | Line | Statement Summary |
| :-: | :--- | :-: | :--- |
| 1 | `rFullPart_pos` / `rFullPart_dvd` / `radical_pow_mul_rFullPart_le` | [L74](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L74), [L79](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L79), [L92](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L92) | Exact radical–$r$-full-part bound $\mathrm{rad}(m)^r B_r(m)^{r-1} \le m^r$ |
| 2 | `generalized_hall_pillai_effective` | [L379](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L379) | Generalized Pillai power-gap effective lower bound for $1/a + 1/b < 1$ |
| 3 | `hall_conjecture_nat` / `hall_conjecture_effective` | [L416](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L416), [L482](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L482) | Marshall Hall's Conjecture (1971): effective asymptotic $|x^3 - y^2| \gg |x|^{1/2-\varepsilon}$ |
| 4 | `frey_szpiro_height_bound` | [L1108](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1108) | Frey height bound for minimal integral Weierstrass models |
| 5 | `szpiro_conjecture_general_minimal` / `szpiro_conjecture_semistable` | [L1147](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1147), [L1169](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1169) | Full Modified Szpiro Conjecture (1981) covering both **additive and semistable** minimal models |
| 6 | `fib_dvd_wallSunSunIndex` | [L1371](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1371) | Rank-of-apparition divisibility $p \mid F_{p - (p/5)}$ via `Zsqrtd 5` & quadratic reciprocity |
| 7 | `exists_non_wall_sun_sun_prime_gt` / `non_wall_sun_sun_primes_infinite` | [L1915](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1915), [L1921](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L1921) | Infinitude of non-Wall–Sun–Sun primes ($\mathbb{Z}/p^2\mathbb{Z}$ Fibonacci lifting + ABC) |
| 8 | `powerful_fibonacci_finite` / `powerful_lucas_finite` | [L2085](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2085), [L2089](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2089) | Finiteness of powerful Fibonacci and Lucas numbers |
| 9 | `erdos_936_exponential_powerful_finite` / `erdos_936_complete` | [L2230](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2230), [L2238](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2238) | Complete Erdős Problem #936 ($2^n \pm 1,\; n! \pm 1$) |
| 10 | `powerful_mersenne_finite` / `powerful_repunits_finite` | [L2248](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2248), [L2263](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2263) | Finiteness of powerful Mersenne numbers and base-$b$ repunits |
| 11 | `erdos_367_ap3_rfull_effective` / `erdos_367_k3_effective` | [L2479](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2479), [L2523](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2523) | Erdős Problem #367 for `k = 3` and all 3-term arithmetic progressions |
| 12 | `adjacent_rfull_part_effective` / `adjacent_threefull_part_bound` | [L2625](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2625), [L2671](abc_conjectures/ClassicalConjecturesFromABCPart2.lean#L2671) | Sharp adjacent $r$-full part bounds ($B_3(n)B_3(n+1) \le C n^{3/2+\varepsilon}$) |

---

## 3. `abc_conjectures/ClassicalConjecturesFromABCPart3.lean` (Volume III — Round 35, 30 Public Theorems)

- **Build & Audit**: `lake build ClassicalConjecturesFromABCPart3` (`EXIT=0`, 0 errors, 0 warnings); `lake env leanchecker ClassicalConjecturesFromABCPart3` (`EXIT=0`); **30/30** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

| # | Theorem | Line | Statement Summary |
| :-: | :--- | :-: | :--- |
| 1 | `isCubefree_iff` / `gpf_ge_of_prime_dvd` / `radical_le_four_pow_gpf` / `radical_pow_le_of_rfull` | [L69](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L69), [L84](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L84), [L96](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L96), [L100](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L100) | Greatest prime factor primitives ($\mathrm{rad}(m) \le 4^{P^+(m)}$) and $r$-full radical bounds |
| 2 | `s_unit_equation_nat_effective_bound` / `s_unit_equation_nat_finite` / `s_unit_equation_rat_effective_bound` / `s_unit_equation_rat_finite` | [L262](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L262), [L271](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L271), [L322](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L322), [L358](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L358) | Mahler (1933) effective rational $S$-unit equation $u + v = 1$ over $\mathbb{Q}$ |
| 3 | `gpf_abc_log_lower_bound` / `erdos_mahler_gpf_consecutive` / `chowla_erdos_gpf_sq_add_one` / `gpf_power_shift_log_lower_bound` | [L409](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L409), [L419](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L419), [L467](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L467), [L557](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L557) | Erdős–Mahler $P^+(n(n+1)) > \frac{1}{2}\ln n$, Chowla–Erdős $P^+(x^2+1) > \frac{2}{5}\ln x$, power shifts $P^+(a x^m + b) > \frac{1}{4}\ln x$ |
| 4 | `rfull_values_polynomial_finite` / `threefull_values_quad_finite` / `powerful_values_high_deg_finite` | [L696](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L696), [L734](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L734), [L742](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L742) | Finiteness of $r$-full values of $a x^d + b$ when $1/d + 1/r < 1$ |
| 5 | `cubefree_values_all_degrees_positive_density` / `cubefree_values_all_degrees_infinite` | [L1244](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1244), [L1292](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1292) | Granville-type positive lower density & infinitude of cubefree values of $a x^d + b$ for **all degrees $d \ge 2$** |
| 6 | `exists_non_wieferich_prime_mod_gt` / `graves_murty_non_wieferich_congruence_infinite` / `powerful_cyclotomic_eval_finite` | [L1666](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1666), [L1689](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1689), [L1705](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1705) | Graves–Murty (2013) non-Wieferich primes $p \equiv 1 \pmod k$ ($\forall a \ge 2, k \ge 2$) & powerful $\Phi_k(a^n)$ finiteness |
| 7 | `generalized_fermat_catalan_rfull_effective_bound` / `generalized_fermat_catalan_rfull_finite` / `darmon_granville_generalized_fermat_finite` | [L1990](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L1990), [L2002](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2002), [L2030](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2030) | Darmon–Granville (1995) $A x^p + B y^q = C z^r$ & $(r,s,t)$-full finiteness |
| 8 | `coprime_ap3_fourfull_finite` / `coprime_ap3_perfect_powers_finite` | [L2061](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2061), [L2080](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2080) | Finiteness of coprime 3-term APs of 4-full numbers & perfect powers |
| 9 | `exponential_thue_mahler_pillai_effective_bound` / `exponential_thue_mahler_pillai_finite` / `generalized_ramanujan_nagell_mahler_finite` | [L2179](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2179), [L2195](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2195), [L2297](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2297) | Exponential Thue–Mahler–Pillai & generalized Ramanujan–Nagell–Mahler finiteness |
| 10 | `powerful_cullen_woodall_general_finite` / `powerful_cullen_and_woodall_finite` | [L2463](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2463), [L2483](abc_conjectures/ClassicalConjecturesFromABCPart3.lean#L2483) | Finiteness of powerful Cullen ($n 2^n + 1$) and Woodall ($n 2^n - 1$) numbers |

---

## 4. `abc_conjectures/Erdos366Unconditional.lean` (Round 22 — 9 Public Theorems)

Links `OAI.NumberTheory.ABC.Effective.log_radical_bound` with `Erdos366Unconditional/BareCore.lean` (0 errors, 0 warnings, 9/9 standard axioms):
- `erdos366_weaker_unconditional_finiteness` ([L240](abc_conjectures/Erdos366Unconditional.lean#L240)): `Set.Finite` + effective upper bound $n + 1 < 3^{\mathrm{oaiHeightThresholdNat}(1,3)}$.
- `three_consecutive_powerful_unconditional_finiteness` ([L272](abc_conjectures/Erdos366Unconditional.lean#L272)): `Set.Finite` for three consecutive powerful integers.
- Plus full Erdős #366 `(2-full, 3-full)` finiteness, all adjacent $(r, s)$-full pairs with $1/r + 1/s < 1$, and bounded decidability reduction.

---

## 5. `erdos366_bare/` (Rounds 21, 23–32, 36–40 — Zero-ABC, Zero-Mathlib Bare Lean 4.33.1)

Every file in `erdos366_bare/` imports **only** `import Lean` (no Mathlib, no `OAI`, no `sorry`, no `native_decide`, no `set_option`, zero warnings, strictly standard/zero axioms).

### 5.1 Foundation & Small-Core / Early-Odd Rounds (Rounds 21 & 23–32)
- **Global $n > 10^{12}$ & Odd-Index Base**: `global_adjacent_threefull_gt_1e12` ([L18033](erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18033)), `round30_cube_all_branches_master_trichotomy` ([L19164](erdos366_bare/CubeAllBranchesCoupledClosures.lean#L19164)).
- **Complete `k = 1` Small Cores $a_0', b_0' \le 33$**: `round32_small_core_le33_master` ([L20187](erdos366_bare/SmallCoreLe33Obstructions.lean#L20187)), forcing all residual general `k = 1` cores to satisfy $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$.

### 5.2 Round 36: `OddIndexK5K7AndGlobal1e14Obstructions.lean` (21,617 lines — 24 Public Theorems)

Key flagship anchors:
- `global_adjacent_threefull_gt_1e14` ([L17341](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L17341)): Global $n > 10^{14}$ (exhausting all 198,767 3-full integers $\le 10^{14}$ via 44-prime Primorial-GCD).
- `cube_square_P_all_branches_gt_16e84` ([L19325](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L19325)) & `cube_three_square_Q_unconditional_gt_432e84` ([L19429](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L19429)): `k = 3` Regime I $> 16 \times 10^{84}$ & Regime II $> 432 \times 10^{84}$.
- `pell_neg1_five_mod8` ([L20042](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L20042)), `fib_lte_mod_p_cube` ([L20397](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L20397)), `five_master_structural_dichotomy` ([L20894](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L20894)): Negative Pell-5 mod-8 miracle, universal `k = 5` 6th powers, and Regime B $> 10^{4.809 \times 10^{25}}$ (zero ABC).
- `odd_prime_mod4_eq3_branch3_dual_sixth_power` ([L21167](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L21167)), `seven_complete_structural_obstructions` ([L21274](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L21274)), `odd_prime_hmin_valuation_pin` ([L21378](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L21378)), `cube_hmin_27adic_and_regimeII_exact_pin` ([L21478](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L21478)), `round36_global_1e14_and_odd_index_master` ([L21557](erdos366_bare/OddIndexK5K7AndGlobal1e14Obstructions.lean#L21557)).

### 5.3 Round 37: `SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean` (14,464 lines — 16 Public Theorems)

- `fibPairMod_spec` ([L10930](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L10930)), `k5R37Exponent_gt_four_times_10_pow_1345` ([L11198](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L11198), zero axioms), `five_complete_super_googolplex_dichotomy` ([L11545](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L11545)): `k = 5` Regime B $> 10^{10^{1345}}$ + 182 distinct prime cubes (2,019 digits), zero ABC.
- `high_odd_11_13_17_19_V_gt_1e13` ([L12543](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L12543)), `eleven_all_branches_gt_1e149_and_branch3_dual_sixth` ([L12731](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L12731)), `thirteen_all_branches_gt_167e174` ([L12790](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L12790)), `seventeen_all_branches_gt_429e228` ([L12812](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L12812)), `nineteen_all_branches_gt_687e255_and_branch3_dual_sixth` ([L12834](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L12834)).
- `smaller_square_unconditional_gt_1e18` ([L14079](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L14079)), `twice_square_unconditional_gt_2e18` ([L14112](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L14112)), `thrice_square_unconditional_gt_3e18` ([L14174](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L14174)), `round37_square_and_small_core_master` ([L14333](erdos366_bare/SuperGoogolplexK5HighOddAnd1e18FrontierObstructions.lean#L14333)).

### 5.4 Round 38: `CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean` (12,853 lines — 18 Public Theorems)

- `tuPairMod_spec` ([L9573](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L9573)), `pell3_complete_and_identities` ([L9632](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L9632)), `lucasU_and_T_lte_mod_p_cube` ([L9898](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L9898)), `k3R38_exponents_gt_super_googolplex` ([L10039](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L10039), zero axioms).
- `cube_regimeI_inter_regimeII_super_googolplex` ([L10586](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L10586)), `cube_regimeII_square_U_super_googolplex` ([L10981](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L10981)), `cube_regimeI_and_II_square_V_obstructions` ([L11308](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11308)), `cube_regimeI_and_II_decoupling_sixth_power` ([L11376](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11376)).
- `sq_add_two_eq_cube_unique` ([L11512](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11512)), `sq_add_two_ne_nine_cube_hasse_failure` ([L11517](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11517)), `cube_regimeI_Q_ne_pow3_cubes` ([L11628](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11628)), `cube_regimeI_branch1b_Q_mod9_annihilation` ([L11659](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11659)).
- `eisenstein_cube_mod9_and_cubic_res3_iff` ([L11850](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L11850)), `cube_regimeII_eisenstein_unconditional_obstructions` ([L12219](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L12219)), `cube_regimeII_hmin_cubic_res3_annihilation` ([L12346](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L12346)), `cube_branch4_hmin_cubic_res3_complementary_annihilation` ([L12524](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L12524)), `cube_v3_eq2_cubic_res3_exact_complementarity` ([L12715](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L12715)), `round38_cube_deep_algebraic_master` ([L12768](erdos366_bare/CubeDeepAlgebraicAndSuperGoogolplexObstructions.lean#L12768)).

### 5.5 Round 39: `CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean` (15,189 lines — 19 Public Theorems)

- **Real Quadratic UFD $\mathbb{Z}[\sqrt{6}]$**: `z6_norm_euclidean_div` ([L11217](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L11217)), `pell6_complete_and_z6_unit_mod9` ([L11706](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L11706)), `z6_cube_mod9_and_cubic_res3_iff` ([L11845](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L11845)), `cube_regimeII_hmin_P_z6_cubic_res3_annihilation` ([L12155](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L12155)), `z6_cubic_res3_concrete_certs` ([L12292](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L12292)).
- **$\mathbb{Z}[\sqrt{-2}]$ Multi-Prime Hasse Failure & $4/9$ Kill**: `z2_cube_mod9_and_cubic_res3_iff` ([L12454](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L12454)), `sq_add_two_ne_nine_multiprime_cube_hasse_failure` ([L12632](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L12632)), `cube_regimeI_Q_z2_mod9_obstructions` ([L12836](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L12836)), `cube_regimeI_v3_eq2_Q_killed_primes_cert` ([L13026](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13026)), `cube_regimeI_U_and_PQ_quadratic_closures` ([L13043](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13043)).
- **Pell-6 & Pell-2 Super-Googolplex + 4-Parity Closure**: `tu6PairMod_spec` ([L13247](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13247)), `lucas6_lte_mod_p_sq` ([L13338](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13338)), `tu2PairMod_spec` ([L13465](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13465)), `pell2_complete_and_lte_mod_p_sq` ([L13569](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13569)), `k3R39_exponents_gt_super_googolplex` ([L13715](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L13715), zero axioms), `cube_regimeI_and_II_pell6_super_googolplex` ([L14375](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L14375)), `cube_regimeI_and_II_pell2_obstructions` ([L14933](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L14933)), `cube_regimeII_hmin_all_2pow_3pow_sq_annihilation` ([L15016](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L15016)), `round39_cube_z6_z2_pell6_pell2_master` ([L15086](erdos366_bare/CubeZ6Z2CubicReciprocityAndPell6Pell2Obstructions.lean#L15086)).

### 5.6 Round 40: `CubePell5MultAndHasseKernelObstructions.lean` (14,947 lines — 17 Public Theorems)

| # | Theorem | Line | Core Mathematical Content |
| :-: | :--- | :-: | :--- |
| 1 | `pellDPairMod_spec` | [L11186](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L11186) | Generic strict $O(\log k)$ Pell-$D$ modular matrix power specification |
| 2 | `pellD_complete_and_lte_mod_p_sq` | [L11333](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L11333) | Generic Pell-$D$ completeness, $p \mid D \implies p \mid k$, and unified mod-$p^2$ Lucas LTE |
| 3 | `k3R40_exponents_gt_super_googolplex` | [L11577](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L11577) | Zero-axiom certification of all 6 super-googolplex exponents ($> 10^{143}, 10^{141}, 10^{144}, 10^{147}, 10^{153}, 10^{167}$) |
| 4 | `cube_regimeI_and_II_pell5_super_googolplex` | [L12663](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L12663) | Pell-5 dual-regime explosion: $> 10^{10^{143}}$ (41 primes) + 569-digit $5^3 P_5^4 \mid \min$ |
| 5 | `cube_regimeI_and_II_pell10_super_googolplex` | [L12742](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L12742) | Pell-10 dual-regime explosion: $> 10^{10^{141}}$ (37 primes) + 562-digit $5^3 P_{10}^4 \mid \min$ |
| 6 | `cube_regimeI_and_II_pell15_super_googolplex` | [L12821](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L12821) | Pell-15 dual-regime explosion: $> 10^{10^{144}}$ (39 primes) + 574-digit $5^3 P_{15}^4 \mid \min$ |
| 7 | `cube_regimeI_and_II_pell30_super_googolplex` | [L12906](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L12906) | Pell-30 dual-regime explosion: $> 10^{10^{147}}$ (38 primes) + 585-digit $5^3 P_{30}^4 \mid \min$ |
| 8 | `cube_regimeI_and_II_all_five_odd_four_parity_super_googolplex` | [L12994](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L12994) | **100% four-parity UNCONDITIONAL closure** of ALL $V' = 2^a 3^b 5^{2t+1} Y^2 > 10^{10^{141}}$ in BOTH regimes (ZERO `hmin`) |
| 9 | `pell_integral_hasse_failures_three_infinite_families` | [L13050](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L13050) | Three infinite genuine integral Hasse-principle failure families ($D = a^2+2, 9b^2+3;\; e = 4b^2-1$) + local certs |
| 10 | `cube_regimeI_and_II_infinite_hasse_kernel_closures` | [L13272](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L13272) | Unconditional all-height closure of $3d = a^2+2$ ($97, 409, \dots$), $d = 3b^2+1$ ($193, 433, \dots$), and $e = 4b^2-1$ ($323, \dots$) |
| 11 | `pell_parametric_mod3_rigidity_two_infinite_families` | [L13312](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L13312) | Two infinite global-vs-local mod-3 rigidity families ($e = 9c^2+2 \Rightarrow 3 \mid x$, $d = 27c^2-2 \Rightarrow 3 \mid z$) + mod-9 local counter-witnesses |
| 12 | `cube_hmin_infinite_kernel_closures_e11_e83_d241` | [L13508](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L13508) | `hmin` all-height kernel closures: Regime I kills $e = 9c^2+2$ ($11, 83, \dots$), Regime II kills $d = 27c^2-2$ ($241, \dots$) |
| 13 | `pell2_odd_double_four_factor_and_phi12_mod12` | [L13716](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L13716) | Pell-2 odd-double 4-factor coprime split ($2, 3 \nmid H_t P_t$) & universal $\Phi_{12}(h) \implies p \equiv 1 \pmod{12}$ |
| 14 | `cube_regimeI_and_II_pell2_10_and_14_super_googolplex` | [L14156](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L14156) | Pell-2 $10 \mid m > 10^{10^{153}}$ (610-digit divisor) & $14 \mid m > 10^{10^{167}}$ (666-digit divisor) + residual $H_t, P_t$ 100% 2-full |
| 15 | `cube_regimeI_hmin_pell2_residual_phi12_17of18_annihilation` | [L14244](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L14244) | `hmin` Regime I Pell-2 residual $\Phi_{12}$ **17/18 annihilation** ($p \equiv 1 \pmod{36} \land 73 \le p$, killing $271, 307, 523$) |
| 16 | `cube_regimeI_square_w_and_w1_obstructions` | [L14700](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L14700) | Regime I $w = y^2$ ($4 \mid y$, $y^2+1$ 3-full & $\ne z^2, z^3$ via $\mathbb{Z}[i]$ UFD, coprime 3-full split of $V'+1$) & $w+1 = y^2$ mod-12 law |
| 17 | `round40_cube_pell5_hasse_and_pell2_residual_master` | [L14848](erdos366_bare/CubePell5MultAndHasseKernelObstructions.lean#L14848) | **Round 40 Grand Master Synthesis Theorem** unifying all four pillars |
