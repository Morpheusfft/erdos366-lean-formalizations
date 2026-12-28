# Round 29：全局相邻 3-Full 下界 $> 10^{12}$、Euler FLT $n = 3$ 与 `k = 3` 全四分支阻碍、以及全体奇指标 $k \ge 3$ 分圆导体与高度爆炸（$> 16 \times 10^{36}$）

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 29）在**零极小性假设 `hmin`、零 `Squarefree a'/b'`、零 Mathlib** 下，取得五大跨越式无条件结果：
>   1. **全局原猜想（覆盖全部指标 $k$）**：首次在纯内核中将无条件全局相邻 3-full 下界从 Round 22 的 $8{,}192$ 跃升 $1.22 \times 10^8$ 倍至 **$n > 10^{12}$**（直接作用于原开放猜想 `ThreeFull n ∧ ThreeFull (n + 1)`），无条件击穿全局 $\mathrm{ABC}(1/3)$ 阈值 $B \le 10^{12}+1$、$\mathrm{ABC}(1/4)$ 乘子 $K \le 100$ 与 $\mathrm{ABC}(1/5)$ 乘子 $K \le 251$；
>   2. **Euler 1770 费马大定理 $n = 3$（裸 Lean 4 零 Mathlib）**：完整形式化 $x^3 + y^3 = z^3 \implies x = 0 \lor y = 0 \lor z = 0$（艾森斯坦整数环 $\mathbb{Z}[\omega]$ 无限下降），并彻底解出 $u^2 \pm u + 1 = 3z^3$ 在 $\mathbb{Z}$ 上的全部整数解；
>   3. **`k = 3` 全四分支统一阻碍**：分支 1a（$V' \equiv 1 \pmod 3$）给出四元同时强大系统（`ThreeFull V' ∧ ThreeFull (V'+1) ∧ TwoFull (4V'+1) ∧ TwoFull (4V'+3)`）且在**极小反例 `hmin` 下 100% 闭合（`False`）**；分支 1b/2/3 给出纯立方艾森斯坦/FLT3 阻碍；**四分支统一**（零 `hmin`）实现 **$V' > 10^{12} \implies \min(n_1, n_2) > 16 \times 10^{36}$**；
>   4. **全体奇素数 $q \ge 5$ 分圆双导体二次下界与模 4 / 模 8 刚性**：对任意整除 $k$ 的奇素数 $q \ge 5$（零 `hmin`），无条件证明 $2q - 1 \le d_a, d_b$ 与 $(2q-1)(2q+1) \le d_a d_b$，细化至 $k=5$（$209$，$P_2, Q_2$ 永非平方，强制 $p^6 \mid n_1 n_2$）、$k=7$（$377$，$Q_3 \equiv 7 \pmod 8$ 永非偶次幂，$7 \nmid V' \implies p \ge 43$）、$k=11$（$989$）、$k=13$（$4{,}187$）；
>   5. **全体奇指标 $k \ge 3$（素数或合数、无穷全覆、零 `hmin`）统一高度爆炸总定理**：对**一切奇整数 $k \ge 3$**（$k = 3, 5, 7, 9, 11, \dots, \infty$），无条件证毕 **$\min(n_1, n_2) > 16 \times 10^{36}$**（其中 $5 \mid k \implies > 256 \times 10^{60}$，$7 \mid k \implies > 4096 \times 10^{84}$，$11 \mid k \implies > 10^{105}$，$13 \mid k \implies > 10^{124}$）。
> - **仍然真正开放的区域**：全局 $n > 10^{12}$（尤其是 `k = 1` 一般核 $a_0', b_0' \ge 17,\; a_0' b_0' \ge 323$ 与 `k = 2` 平方端点高高度区），以及全体奇指标 $k \ge 3$ 在各自无条件爆炸门槛（$16 \times 10^{36}$ / $256 \times 10^{60}$ / $4096 \times 10^{84}$ / $10^{105}$ / $10^{124}$）之上的存在性判定，数学上**依然开放**。
> - Round 21–28 既有基线文件及 `oai_abc_erdos366/upstream_oai/` **零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [OddIndexAndCubeAllBranchesObstructions.lean](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean) | 18,842 行独立单文件（1,144,259 字节），`import Lean` ONLY，零 Mathlib、零 `Real`/`Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、**110 条**本轮纯内核 `by decide` 证书（4 条素数覆盖证书 + 100 条 $10^{12}$ 统一 `3/5/7` 证书 + 4 条 $10^9$ `11/13` 证书 + 1 条 $10^3$ `17/19` 证书 + 1 条 `79153` 素性证书，全部在默认 200,000 心跳内）；全量冷编译 **`R29_STANDALONE_EXIT=0`**（耗时 `00:08:06.22`，**0 错误，0 警告**），全部 **22 条**本轮公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [odd_index_cube_all_branches_cert.py](../../certs/odd_index_cube_all_branches_cert.py) | 独立证书全绿（`R29_CERT2_EXIT=0`, `PARI_R29_ALL_OK=1`, `ALL_ROUND29_CERTS_PASSED=1`，耗时 `0.16s`），独立复验全部 **41,136** 个 $M = a^3 b^4 c^5 \le 10^{12}$ 唯一规范 3-full 枚举、3,721 个 $\le 10^9$ 枚举、全部 4 个 Chebyshev 异常值的 PARI/GP 精确分解、秩 0 扭 3 费马三次曲线 $E: Y^2 = X^3 - 432$ 与 Thue 方程 $4y^3 - z^3 = \pm 3$ |
| **Layer 3 (中文数学与形式化报告)** | [odd_index_cube_all_branches_obstructions.md](./odd_index_cube_all_branches_obstructions.md) | 本文件，完整记录五大核心数学与形式化突破、22 条公开主定理精确行号索引与剩余真正瓶颈 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留；Round 21–28 独立基线与 `oai_abc_erdos366/upstream_oai/` 零改动 |

---

## 2. 本轮五大数学与形式化突破（全部裸 Lean 4，零 Mathlib，零 `hmin`）

### 突破一：裸 Lean 4 完整形式化 Euler 1770 费马大定理 $n = 3$ 与 $u^2 \pm u + 1 = 3z^3$ 全解
- **Lean 定理**：
  - [`euler_flt3_int`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15185)：$\forall x, y, z \in \mathbb{Z},\; x^3 + y^3 = z^3 \implies x = 0 \lor y = 0 \lor z = 0$
  - [`sq_add_self_add_one_eq_three_cube`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15197)：$u^2 + u + 1 = 3z^3 \iff (u, z) \in \{(1, 1), (-2, 1)\}$
  - [`sq_sub_self_add_one_eq_three_cube`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15231)：$u^2 - u + 1 = 3z^3 \iff (u, z) \in \{(-1, 1), (2, 1)\}$
- **核心机制**：
  - 对非零互素解 $x^3 + y^3 + z^3 = 0$（取唯一偶数元为 $z$），作替换 $p = (x+y)/2,\; q = (x-y)/2$，化为 $2p(p^2 + 3q^2) = (-z)^3$。
  - 利用基础库已建的艾森斯坦整数环 `EisInt`（$\mathbb{Z}[\omega]$）唯一分解（`eis_bezout`、`eis_coprime_pow_up_to_unit`、`eis_unit_iff`），证得素本原方程 $a^2 + 3b^2 = s^3$（$3 \nmid a,\; a+b$ 奇）必对应立方元 $\gamma^3 = a + b\sqrt{-3}$（通过 6 个单位分类排除含非平凡单位因子情形），从而在 $3 \mid p$ 与 $3 \nmid p$ 两种情形下分别严格递降 $|A B_1 C| < |xyz|$，完成 Euler 1770 经典无限下降！
  - 由恒等式 $(u + 2)^3 + (1 - u)^3 = 9(u^2 + u + 1)$，令 $u^2 + u + 1 = 3z^3$ 即刻化为 $(u+2)^3 + (1-u)^3 = (3z)^3$，一步由 `euler_flt3_int` 彻底求解 $u^2 \pm u + 1 = 3z^3$。

### 突破二：`k = 3` 全四分支（Branch 1a, 1b, 2, 3）统一结构与纯立方阻碍
- **Lean 定理**：
  - [`cube_branch1a_quadruple_powerful_and_minimal_closed`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15299)：在分支 1a（$V' \equiv 1 \pmod 3$）中，零 `hmin` 下同时导出四元强大系统 `ThreeFull V' ∧ ThreeFull (V'+1) ∧ TwoFull (4V'+1) ∧ TwoFull (4V'+3)` 及双侧 $p_a, p_b \ge 5$ 导体（$p_a^4 \mid n_1, p_a \mid d_a, p_b^4 \mid n_2, p_b \mid d_b$）；**并在任意极小反例 `hmin` 下直接导出 `False`（分支 1a 100% 闭合）**！
  - [`cube_branch1b_pure_cube_obstruction`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15425)：在分支 1b（$V' \equiv 2 \pmod 3$）中，零 `hmin` 下有 `ThreeFull V' ∧ TwoFull (4V'+3)`；一旦 $V' = y^3$，则 $M = (y^2 - y + 1)/3$ 是全素因子 $\equiv 1 \pmod 6$ 的 3-full 数，且由 `sq_sub_self_add_one_eq_three_cube` 永非纯立方，强制存在 $p \equiv 1 \pmod 6,\; p \ge 7$ 满足 $p^4 \mid M,\; 3 \nmid v_p(M),\; p^4 \mid \max(n_1, n_2)$。
  - [`cube_branches23_pure_cube_obstruction`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15583)：在分支 2、3（以及分支 4，统一条件 $3 \mid V'$）中，零 `hmin` 下有 `ThreeFull (V'+1) ∧ TwoFull (4V'+1)`；无论 $V'+1 = y^3$ 还是 Chebyshev 因子 $4V'+1 = z^3$，对应商 $(y^2+y+1)/3$ 或 $(z^2+z+1)/3$ 均由 `sq_add_self_add_one_eq_three_cube` 永非纯立方，强制 $p \equiv 1 \pmod 6,\; p \ge 7,\; p^4 \mid \min(n_1, n_2)$。

### 突破三：全体奇素数 $q \ge 5$ 整除 $k$ 的通用分圆双导体律与模 4 / 模 8 刚性
- **Lean 定理**：
  - [`chebQ_mod4_universal`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15874)：对一切 $V, t \in \mathbb{N}$，恒有 $Q_t(V) \equiv 2t + 1 \pmod 4$；
  - [`chebPQ_mod8_dichotomy`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15890)：当 $8 \mid V$ 或 $8 \mid V+1$ 时，$(P_t(V), Q_t(V)) \bmod 8$ 精确呈 4-周期二分律；
  - [`odd_prime_ge5_cyclotomic_dual_conductor_law`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15942)：对**任意奇素数 $q \ge 5$ 与 $q \mid k$**（零 `hmin`、零 `Squarefree a'/b'`）：
    1. 必存在**两个互异奇素数 $p_a \ne p_b$** 满足 $p_a, p_b \equiv \pm 1 \pmod{2q}$、$p_a^4 \mid n_1, p_a \mid d_a, p_b^4 \mid n_2, p_b \mid d_b$；
    2. 通用二次导体下界：**$2q - 1 \le d_a,\; 2q - 1 \le d_b,\; (2q - 1)(2q + 1) \le d_a d_b$**；
    3. 当 $q \equiv 3 \pmod 4$ 且 $q \nmid V'$ 时，由 $Q_t(V') \equiv 3 \pmod 4$ 与 $Q_t$ 的 2-full 性强制存在素数 $p \equiv 3 \pmod 4$ 且 $p \equiv \pm 1 \pmod{2q}$ 满足 $p^3 \mid Q_t(V'),\; p^6 \mid \min(n_1, n_2),\; p \mid d_a d_b$！
  - [`fifth_index_structural_obstructions`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16237)：$5 \mid k \implies 11 \le d_a, d_b,\; 209 \le d_a d_b$；由恒等式 $4P_2(V') = (8V'+3)^2 - 5$ 与 $4Q_2(V') = (8V'+5)^2 - 5$ 证得 $P_2(V'), Q_2(V')$ **永非完全平方数**，强制存在 $p \ge 11,\; p \equiv \pm 1 \pmod{10}$ 满足 $p^6 \mid n_1 n_2,\; p \mid d_a d_b$；
  - [`seventh_index_structural_obstructions`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16436)：$7 \mid k \implies 13 \le d_a, d_b,\; 377 \le d_a d_b$；$Q_3(V') \equiv 7 \pmod 8$ **永非任何偶次幂 $Y^{2r}$**；当 $7 \nmid V'$ 时强制 $p \ge 43$（$p \equiv 15, 27 \pmod{28}$）满足 $p^3 \mid Q_3(V'),\; p^6 \mid \min(n_1, n_2)$；
  - [`eleventh_thirteenth_conductor_bounds`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16494)：$11 \mid k \implies 23 \le d_a, d_b,\; 989 \le d_a d_b$；$13 \mid k \implies 53 \le d_a, d_b,\; 4{,}187 \le d_a d_b$。

### 突破四：规范 3-Full 参数化与全局原猜想无条件下界 $n > 10^{12}$（较 Round 22 跃升 $1.22 \times 10^8$ 倍）
- **Lean 定理**：
  - [`exists_canonical_threefull_cubed`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16614)：任意 3-full 正整数皆可唯一规范参数化为 $M = a^3 b^4 c^5$（$a, b, c \ge 1$，$b, c$ 无平方且互素）；
  - [`not3FullAway357Le1e12_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16905)（25 个素数 $2\text{--}97$，$101^6 > 10^{12}+1$）、[`not3FullAway1113Le1e9_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L17041)（13 个素数 $2\text{--}41$，$43^6 > 10^9+1$）、[`not3FullAway1719Le1e3_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L17162)（3 个素数 $2, 3, 5$，$7^4 > 1001$）；
  - [`global_adjacent_threefull_gt_1e12`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18033)：通过仅 **100 条**心跳安全纯内核 `by decide` 证书一次性扫尽全部 **41,136** 个 $M \le 10^{12}$ 的 3-full 整数，直接在**原开放猜想（全部 $k$，零 `hmin`）**上无条件证毕：
    $$\forall n > 0,\quad \mathrm{ThreeFull}(n) \land \mathrm{ThreeFull}(n+1) \implies n > 10^{12},$$
    并直接击穿全局 $\mathrm{ABC}(1/3)$ 阈值 $B \le 10^{12}+1$、$\mathrm{ABC}(1/4)$ 乘子 $K \le 100$ 与 $\mathrm{ABC}(1/5)$ 乘子 $K \le 251$！

### 突破五：零极小性全体奇指标 $k \ge 3$ 高度爆炸阶梯与统一总定理（$> 16 \times 10^{36}$）
- **核心数学洞察**：利用统一的单趟剥离 `{3, 5, 7}` 证书（`r29Ok357`），我们在 $M \le 10^{12}$ 范围内同时筛尽 $q \in \{3, 5, 7\}$ 的全部 $V'$ 候选，仅遗留 6 个具体小值 $V' \in \{7, 8, 15, 63, 80, 2400\}$，其中 3 个被素因子整除性立毙，其余 3 个由 Chebyshev 因子显式单次素因子击毙：
  - $q = 3, V' = 8$：$Q_1(8) = 35 = 5 \cdot 7$（$5 \parallel 35$，违背 `odd_prime_cheb_powerful_factors`）；
  - $q = 5, V' = 80$：$Q_2(80) = 104{,}005 = 5 \cdot 11 \cdot 31 \cdot 61$（$11 \parallel Q_2(80)$）；
  - $q = 7, V' = 7$：$Q_3(7) = 27{,}839 = 7 \cdot 41 \cdot 97$（$41 \parallel Q_3(7)$）。
  对 $q \in \{11, 13\}$（$10^9$ 内零幸存）、$q = 17$（$10^3$ 内唯一幸存 $V' = 16$ 被素数 $79{,}153 \parallel P_8(16)$ 击毙 $\implies V' > 1000 \implies \min > 1001 \cdot 4005^{16} \gg 16 \times 10^{36}$）、$q = 19$（唯一幸存 $V' = 512$ 本身已满足 $512 \cdot 2049^{18} > 2.2 \times 10^{62} \gg 16 \times 10^{36}$），以及全体素数 $q \ge 23$（若 $q \nmid V'(V'+1)$ 则 $V' > 10^{12}$，若 $q \mid V'(V'+1)$ 则 $V' \ge q - 1 \ge 22$ 本身已满足 $22 \cdot 89^{22} > 1.68 \times 10^{44} > 16 \times 10^{36}$），实现**对一切奇数 $k \ge 3$（素数或合数、无穷全覆）的无缝闭合阶梯**：

| 指标条件（零 `hmin`，零 `Squarefree a'/b'`） | 已证 $V'$ 下界 | 已证 $\min(n_1, n_2)$ 无条件爆炸下界 | 已证导体下界 $(d_a, d_b, d_a d_b)$ | 击穿 $\mathrm{ABC}(1/4)$ $K$ | 击穿 $\mathrm{ABC}(1/5)$ $K$ | Lean 主定理锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **全局原猜想（全部 $k$）** | — | **$n > 10^{12}$** | — | $K \le 100$ | $K \le 251$ | [`global_adjacent_threefull_gt_1e12`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18033) |
| **`3 ∣ k`（`k = 3` 全四分支统一）** | $V' > 10^{12}$ | **$> 16 \times 10^{36}$** | 分支 1a: $\ge (5, 5, 35)$ | $K \le 1{,}587{,}401$ | $K \le 27{,}594{,}593$ | [`cube_all_four_branches_unconditional_gt_16e36`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18305) |
| **`5 ∣ k`** | $V' > 10^{12}$ | **$> 256 \times 10^{60}$** | $\ge (11, 11, 209)$ | $K \le 25{,}198{,}420{,}997$ | $K \le 3{,}031{,}433{,}133{,}020$ | [`fifth_index_unconditional_gt_256e60`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18364) |
| **`7 ∣ k`** | $V' > 10^{12}$ | **$> 4096 \times 10^{84}$** | $\ge (13, 13, 377)$ | $K \le 4 \times 10^{14}$ | $K \le 3.33 \times 10^{17}$ | [`seventh_index_unconditional_gt_4096e84`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18404) |
| **`11 ∣ k`** | $V' > 10^9$ | **$> 10^{105}$** | $\ge (23, 23, 989)$ | — | — | [`eleventh_thirteenth_unconditional_explosion`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18502) |
| **`13 ∣ k`** | $V' > 10^9$ | **$> 10^{124}$** | $\ge (53, 53, 4{,}187)$ | — | — | [`eleventh_thirteenth_unconditional_explosion`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18502) |
| **全体奇指标 $k \ge 3$（无穷总定理）** | $q \le 7: > 10^{12}$；$q \in \{11,13\}: > 10^9$；$q=17: > 10^3$；$q=19: \ge 512$；$q \ge 23: \ge 22$ | **统一 $> 16 \times 10^{36}$** | $\forall q \ge 5, q \mid k: \ge (2q-1, 2q-1, 4q^2-1)$ | **$K \le 1{,}587{,}401$** | **$K \le 27{,}594{,}593$** | [`round29_all_odd_indices_ge3_unconditional_master`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18600) |

---

## 3. 全部 22 条 Round 29 公开主定理精确行号与公理核验索引

所有定理均位于 [OddIndexAndCubeAllBranchesObstructions.lean](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean) 的 `namespace OddIndexAndCubeAllBranchesObstructions` 内，全部 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]`：

1. [`euler_flt3_int`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15185)（Euler 1770 费马大定理 $n = 3$）
2. [`sq_add_self_add_one_eq_three_cube`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15197)（$u^2 + u + 1 = 3z^3$ 完整整数解）
3. [`sq_sub_self_add_one_eq_three_cube`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15231)（$u^2 - u + 1 = 3z^3$ 完整整数解）
4. [`cube_branch1a_quadruple_powerful_and_minimal_closed`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15299)（`k = 3` 分支 1a 四元强大系统与极小反例 100% 闭合）
5. [`cube_branch1b_pure_cube_obstruction`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15425)（`k = 3` 分支 1b 纯立方艾森斯坦/FLT3 阻碍）
6. [`cube_branches23_pure_cube_obstruction`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15583)（`k = 3` 分支 2/3 对偶纯立方艾森斯坦/FLT3 阻碍）
7. [`chebQ_mod4_universal`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15874)（全局 $Q_t(V) \equiv 2t + 1 \pmod 4$ 定律）
8. [`chebPQ_mod8_dichotomy`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15890)（$8 \mid V$ 与 $8 \mid V+1$ 下 $(P_t, Q_t) \bmod 8$ 4-周期二分律）
9. [`odd_prime_ge5_cyclotomic_dual_conductor_law`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L15942)（全体奇素数 $q \ge 5$ 分圆双导体二次下界与 $q \equiv 3 \pmod 4$ 刚性）
10. [`fifth_index_structural_obstructions`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16237)（`k = 5` 非平方与 $p^6 \mid n_1 n_2$、$209 \le d_a d_b$）
11. [`seventh_index_structural_obstructions`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16436)（`k = 7` $Q_3 \equiv 7 \pmod 8$ 非偶次幂、$377 \le d_a d_b$ 与 $p \ge 43$）
12. [`eleventh_thirteenth_conductor_bounds`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16494)（`k = 11` $989 \le d_a d_b$ 与 `k = 13` $4{,}187 \le d_a d_b$）
13. [`exists_canonical_threefull_cubed`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16614)（规范 3-full 参数化 $n = a^3 b^4 c^5$）
14. [`not3FullAway357Le1e12_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L16905)（25 素数 $10^{12}+1$ 剥离 `{3,5,7}` 非 3-full 判定器可靠性）
15. [`not3FullAway1113Le1e9_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L17041)（13 素数 $10^9+1$ 剥离 `{11,13}` 非 3-full 判定器可靠性）
16. [`not3FullAway1719Le1e3_sound`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L17162)（3 素数 $1001$ 剥离 `{17,19}` 非 3-full 判定器可靠性）
17. [`global_adjacent_threefull_gt_1e12`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18033)（全局原猜想无条件 $n > 10^{12}$ 与全局 ABC 击穿）
18. [`cube_all_four_branches_unconditional_gt_16e36`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18305)（`k = 3` 全四分支统一 $> 16 \times 10^{36}$）
19. [`fifth_index_unconditional_gt_256e60`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18364)（$5 \mid k$ 无条件 $> 256 \times 10^{60}$）
20. [`seventh_index_unconditional_gt_4096e84`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18404)（$7 \mid k$ 无条件 $> 4096 \times 10^{84}$）
21. [`eleventh_thirteenth_unconditional_explosion`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18502)（$11 \mid k$ 无条件 $> 10^{105}$ 与 $13 \mid k$ 无条件 $> 10^{124}$）
22. [`round29_all_odd_indices_ge3_unconditional_master`](../../erdos366_bare/OddIndexAndCubeAllBranchesObstructions.lean#L18600)（**Round 29 全体奇指标 $k \ge 3$ 无条件统一总定理**）

---

## 4. 剩余真正数学瓶颈与后续路线

1. **奇指标全体 $k \ge 3$ 已整体推入 $> 16 \times 10^{36}$ 超高高度区**：进一步完全关闭 `k = 3`（非纯立方四态与分支 1b/2/3）或一般奇指标 $k \ge 5$，需借助 Thue–Mahler / 模曲线 / 超椭圆曲线（如 $y^3 = x^2 \pm x + 1$ 的变体或 $Q_t(V)$ 的 2-full 有限性）的全局有效工具。
2. **最小剩余真实开放窗口仍在 `k = 1`（$a_0', b_0' \ge 17,\; a_0' b_0' \ge 323$）与 `k = 2`（$n > 10^{16}$ / $10^{22}$）**：
   - 在 `k = 1` 侧，本轮将全局下界推过 $10^{12}$ 后，后续可同步推进两类高杠杆方向：一是继续扩大 `k = 1` 小核窗口（$a_0', b_0' \in \{17, 19, 21, 22, 23\}$，其中 $19$ 类数 $h=1$、$23$ 类数 $h=3$ 是首个 **$3 \mid h$** 的虚二次环，需新发展非主理想 3-挠处理或局部/Thue 技术）；二是借助四次/六次有效 Mahler 判据或实二次域基本单位显式上界结构，系统压缩一般 $k = 1$ 的残余核与小导体 $(d_a, d_b)$ 区域。
   - 在 `k = 3` 侧，可结合本轮 `euler_flt3_int` 与 Round 24 的 Ljunggren–Baulin 引擎，冲击分支 1b/2/3 的双因子同时纯立方 / 平方-立方耦合关闭（如 $4V'+1 = z^3 \land V'+1 = y^3$ 或 $4V'+3 = 3z^2$ 耦合 Thue 方程）。
