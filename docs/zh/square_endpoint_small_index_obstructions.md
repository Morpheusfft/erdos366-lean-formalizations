# Round 26：`k = 2`（偶指标）平方端点与 `k = 1` 首批小核窗口的零极小性全阻碍

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 26）对**全部 `k = 2`（偶指标）平方端点分支**（$n + 1 = X^2$ 与 $n = X^2$）及**首批 `k = 1` 小核窗口**（$a_0' = 2 \lor b_0' = 2$ 即 $2X^2 \pm 1$，以及 $a_0' = 3 \lor b_0' = 3$ 即 $3X^2 \pm 1$）在**零极小性假设 `hmin`** 下给出了完整的纯整数高度下界、高斯环 $\mathbb{Z}[i]$ / $\mathbb{Z}[\sqrt{-2}]$ / 艾森斯坦环 $\mathbb{Z}[\omega]$ 立方律与全域整数湮灭表，并将剩余 `k = 1` 规范无平方 Pell 核强制推高至 $a_0' \ge 5,\; b_0' \ge 5,\; a_0' b_0' \ge 30$；但高高度区域（$n > 10^{22}$、$n > 10^{16}$、$n > 2 \times 10^{14}$、$n > 3 \times 10^{16}$）以及一般小核 $a_0' b_0' \ge 30$ 分支本身**仍然开放**。
> - Round 21–25 既有基线文件（[CubeBranch4NonCubeObstructions.lean](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean)、[CubeBranch4PureCubeElimination.lean](../../erdos366_bare/CubeBranch4PureCubeElimination.lean)、[CubeBranch4EisensteinDescent.lean](../../erdos366_bare/CubeBranch4EisensteinDescent.lean)、[EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean) 及 `oai_abc_erdos366/`）**零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [SquareEndpointAndSmallIndexObstructions.lean](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean) | 17,945 行独立单文件，`import Lean` ONLY，零 Mathlib、零 `Real`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、71 条本轮纯内核 `by decide` 证书（全部在默认 20 万心跳内）；全量冷编译 `R26_STANDALONE_EXIT=0`（耗时 `00:07:43.55`，0 错误，0 警告），全部 19 条公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [square_endpoint_small_index_cert.py](../../certs/square_endpoint_small_index_cert.py) | 5 项独立证书全绿（`CERT_EXIT=0`, `PARI_R26_ALL_OK=1`, `ALL_ROUND26_CERTS_PASSED=1`），含 PARI/GP `thue()` 与 Mordell 曲线 `ellanalyticrank`/`elltors` 独立交叉验证 |
| **Layer 3 (中文数学与形式化报告)** | [square_endpoint_small_index_obstructions.md](./square_endpoint_small_index_obstructions.md) | 本文件，完整记录 5 个核心数学与形式化突破、19 条主定理索引与剩余真正障碍 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留，Round 21–25 全部基线文件零改动 |

---

## 2. 本轮五大数学与形式化突破（全部纯整数形式化，零 `hmin`）

### 突破一：通用 $10^{18}$ 分级纯内核非 3-full 判定引擎（零新增素数）
- **Lean 定理**：
  - [`exists_squarefree_pell_core`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L14325)（规范无平方 Pell 核约化）
  - [`not3FullLe1e18_sound`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L14768)（全域 $m \le 10^{18}$ 纯内核非 3-full 判定）
- **核心设计**：完整复用 Round 23 已在核内认证的 169 个素数 $p \le 1009$（`primesPart1` $2\text{--}270$、`primesPart2` $271\text{--}630$、`primesPart3` $631\text{--}1009$），结合精确二分 3/4/5 次整数根排除（直接连乘规避 `Nat.pow` WHNF 开销）：
  - **第一档 `not3FullLe3e14`**（仅用 `primesPart1`，$271^6 = 396{,}109{,}944{,}105{,}121 > 3 \times 10^{14}$）：服务 $n+1=X^2$（$A \le 10^{11}$）与 $2X^2 \pm 1$（$X \le 10^7$）；
  - **第二档 `not3FullLe6e16`**（用 `primesPart1 + primesPart2`，$631^6 = 63{,}121{,}332{,}085{,}847{,}281 > 6 \times 10^{16}$）：服务 $n = X^2$（$X \le 10^8$）与 $3X^2 \pm 1$（$X \le 10^8$）；
  - **第三档 `not3FullLe1e18`**（用全部 169 个素数，$1010^6 = 1{,}061{,}520{,}150{,}601{,}000{,}000 > 10^{18}$）：作为通用公开引擎导出，对任意 $m \le 10^{18}$，剥离全部 $\le 1009$ 素因子后剩余的任何 3-full 数必为单素数 $q \ge 1010$ 的 $q^3, q^4$ 或 $q^5$。

### 突破二：大侧平方端点 $n + 1 = X^2$ 无条件推至 $X > 10^{11}$ 与 $n > 10^{22}$（偶奇 $X$ 全覆盖，零 `hmin`）
- **Lean 定理**：
  - [`euler_1738_sq_sub_one_eq_cube`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L7534)（经典 Euler 1738 纯立方排除）
  - [`larger_square_unconditional_gt_1e22`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L15089)
- **统一奇 3-full 穷举原理**：
  - **偶 $X$ 情形**（$4 \mid X$）：$n = (X-1)(X+1)$ 中 $A = X - 1 \equiv 3 \pmod 4$ 为奇 3-full，且 $A + 2 = X + 1$ 亦必为 3-full；
  - **奇 $X$ 情形**（$X = 2m + 1$）：$n = 4m(m+1)$ 中 $m$ 与 $m+1$ 之一为奇 3-full 数 $A \ge 3$，另一侧剥离全部 2-因子后的奇数部分 $\mathrm{strip}_2(A \pm 1)$ 亦必为 3-full！
  - 通过 21 条纯内核 `by decide` 证书（`cert_r26_lsq_1a..4`）一次性遍历全部 **6,388 个**奇 3-full 三元组 $A = a^3 g^4 i^5 \le 10^{11}$，同步排除 $A+2$（$A \equiv 3 \pmod 4$）与 $\mathrm{strip}_2(A \pm 1)$（$A \ge 3$），从而在**零极小性假设**下无条件证明：
    $$
    10^{11} < X,\qquad 10^{22} < n,\qquad \big(2 \nmid X \implies 2 \times 10^{11} < X \;\land\; 4 \times 10^{22} < n\big),
    $$
    同时保持 Euler 1738 全偶次幂/立方禁令（$\forall y,\; n \ne y^3$；$\forall y, r \ge 1,\; n \ne y^{2r}$），并无条件击杀显式 ABC 界 $B \le 10^{22}$（$\varepsilon = 1/3$）、$K \le 4{,}641$（$\varepsilon = 1/4$）与 $K \le 25{,}118$（$\varepsilon = 1/5$）。

### 突破三：小侧平方端点 $n = X^2$ 无条件推至 $n > 10^{16}$，高斯环模 9 + 模 $p$ 三次互反律与纯 $(3,5)$ 态 $i \ge 17$
- **Lean 定理**：
  - [`lebesgue_1850_full`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L13711)（全指数 $m \ge 2$ 之 $X^2 + 1 \ne y^m$）
  - [`smaller_square_unconditional_gt_1e16`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L15389)
  - [`gaussian_cube_mod9`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L15599)
  - [`gaussian_local_obstr_theorem`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16126)
  - [`sq_add_one_local_annihilations`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16290)
  - [`smaller_square_pure_35_i_ge_17`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16329)
- **无条件 $10^{16}$ 高度下界**：由 $X^2$ 为 3-full 得 $X$ 必为 2-full（规范分解 $X = a^2 b^3$，$b$ 无平方）且 $4 \mid X$。通过 12 条纯内核证书（`cert_r26_ssq_1a..4`）穷举全部 **16,758 个**满足 $4 \mid X$ 的 2-full 整数 $X \le 10^8$ 并用 `not3FullLe6e16` 排除 $X^2 + 1$，无条件证明：
  $$
  10^8 < X,\qquad 10^{16} < n,
  $$
  并击杀显式 ABC 界 $B \le 10^{16}$（$\varepsilon = 1/3$）、$K \le 464$（$\varepsilon = 1/4$）、$K \le 1{,}584$（$\varepsilon = 1/5$）。
- **高斯环 $\mathbb{Z}[i]$ 模 9 立方律 + 模 $p$ 三次互反律**：
  - 在 $(\mathbb{Z}[i]/9)^\times$（72 个单位元）中，任意 $\gamma$（$3 \nmid N(\gamma)$）的立方 $\gamma^3 \bmod 9$ 仅落入 **8 个类**：$\{\pm 1, \pm i, \pm 2 \pm 2i\}$；
  - 对 $p \equiv 1 \pmod{12}$，结合 $\mathbb{F}_p^\times$ 中的模 $p$ 三次互反判据（基于二分逆元 `findInvModBin` 与二进制快速幂 `modPowIntBin`，递归深度 $< 60$），一次性对**全域整数 $X, y \in \mathbb{Z}$**无条件证明：
    - **9 个素数** $p \in \{5, 13, 37, 73, 97, 101, 109, 113, 149\}$：$X^2 + 1 \ne p^2 y^3$；
    - **7 个素数** $p \in \{13, 29, 41, 61, 97, 109, 137\}$：$X^2 + 1 \ne p y^3$。
- **纯 $(3,5)$ 分支 $i \ge 17$ 下界**：若 $X^2 + 1 = a^3 i^5$（$i$ 无平方，素因子皆 $\equiv 1 \pmod 4$），则 $< 17$ 的合法候选仅 $\{1, 5, 13\}$ —— $1$ 由 Lebesgue (1850) 排除，$5, 13$ 由模 9 立方律排除，故无条件强制 **`17 ≤ i`** 且 **`289 ≤ i²`**！

### 突破四：首批 `k = 1` 小核窗口——两倍平方 $2X^2 \pm 1$ 与三倍平方 $3X^2 \pm 1$（零 `hmin`）
- **两倍平方窗口（$a_0' = 2 \lor b_0' = 2$）**：
  - [`twice_square_add_one_ne_cube`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16383)：借助 $\mathbb{Z}[\sqrt{-2}]$ UFD 奇次幂分解无条件证明 $\forall X \ge 1,\; 2X^2 + 1 \ne y^3$；
  - [`z2_cube_mod9`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16489)：在 $(\mathbb{Z}[\sqrt{-2}]/9)^\times$（36 个单位元）中，立方仅占 **4 个类** $\{\pm 1, \pm 2\sqrt{-2}\}$；
  - [`twice_square_add_one_local_annihilations`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16870)：模 $p$ 三次互反律对**全域整数 $X, y \in \mathbb{Z}$**无条件证明 $2X^2 + 1 \ne p^2 y^3$（$p \in \{19, 43, 67, 73\}$）及 $2X^2 + 1 \ne p y^3$（$p \in \{43, 67, 97, 139\}$）；
  - [`twice_square_sub_one_obstructions`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L16895)：对 $n + 1 = 2X^2$ 证明 $2 \mid X$、$n \equiv 7 \pmod 8$、全部素因子 $p \equiv \pm 1 \pmod 8$、禁止一切偶次幂 $n \ne y^{2r}$，且必存在 $p \equiv 7 \pmod 8$（$p \ge 7$）以奇幂且 $\ge 3$ 次整除 $n$；
  - [`twice_square_unconditional_gt_2e14`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L17129)：9 条纯内核证书（`cert_r26_2sq_1a1..3`）穷举全部 **6,972 个** $X \le 10^7$ 候选，无条件证明 **$10^7 < X$ 且 $2 \times 10^{14} < n$**。
- **三倍平方窗口（$a_0' = 3 \lor b_0' = 3$）**：
  - [`thrice_square_add_one_ne_cube`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L17258)：利用 $\mathbb{Z}[\omega]$ 中 $(1+X) + 2X\omega$ 的精确立方分解与全一次因式分解 $(a+b)(2a-b)(a-2b) = 2$，无条件证明当 $3 \mid X,\; X \ge 1$ 时 $3X^2 + 1 \ne y^3$（对应 Mordell 曲线 $Y^2 = U^3 - 27$ 秩 0 且仅含扭点 $(3, 0)$）；
  - [`thrice_square_structural_obstructions`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L17391)：对 $n = 3X^2 \lor n+1 = 3X^2$ 无条件强制 **`12 ∣ X`**；当 $n+1=3X^2$ 时强制 $n \equiv 11 \pmod{12}$、禁止一切偶次幂，且因 $3X^2 - 1 \not\equiv 0 \pmod 7$ 必存在 $p \equiv 3 \pmod 4,\; p \ge 11$ 满足 $p^3 \mid n$ 且 $2 \nmid v_p(n)$；
  - [`thrice_square_unconditional_gt_3e16`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L17592)：24 条纯内核证书（`cert_r26_3sq_1a1..4`）穷举全部 **12,830 个** $12 \mid X,\; X \le 10^8$ 候选，无条件证明 **$10^8 < X$ 且 $3 \times 10^{16} < n$**。

### 突破五：Round 26 统一零极小性主定理与剩余 `k = 1` Pell 核门槛 $a_0' b_0' \ge 30$
- **Lean 定理**：[`round26_square_and_small_core_master`](../../erdos366_bare/SquareEndpointAndSmallIndexObstructions.lean#L17810)

对**任意**规范 3-full 相邻见证 $W$（**零 `hmin`**），将其二次部分规范分解为无平方互素 Pell 核 $(a_0', b_0')$（`Squarefree (a0' * b0')`，满足 $W.n_1 = a_0' X_1^2,\; W.n_2 = b_0' X_2^2$），则必落入以下四类之一：

| 分支窗口 | 规范 Pell 核条件 | 零极小性无条件高度下界 | 额外已证结构阻碍 |
| :--- | :--- | :--- | :--- |
| **`k = 2` 大侧平方端点** | $\max(n_1, n_2) = X^2$（$a_0'=1 \lor b_0'=1$） | **$n > 10^{22}$**（奇 $X$ 更强至 **$n > 4 \times 10^{22}$**） | Euler 1738（非立方/非偶次幂）、击杀 ABC $K_4 \le 4{,}641,\; K_5 \le 25{,}118$ |
| **`k = 2` 小侧平方端点** | $\min(n_1, n_2) = X^2$（$a_0'=1 \lor b_0'=1$） | **$n > 10^{16}$**（$X > 10^8$） | Lebesgue 1850、$\mathbb{Z}[i]$ 模 9 + 模 $p$ 湮灭 16 组素数幂、纯 $(3,5)$ 态 $i \ge 17$ |
| **`k = 1` 两倍平方窗口** | $a_0' = 2 \lor b_0' = 2$ | **$n > 2 \times 10^{14}$**（$X > 10^7$） | $2X^2+1 \ne y^3$、$\mathbb{Z}[\sqrt{-2}]$ 模 9（4/36）+ 模 $p$ 湮灭 8 组、$n+1=2X^2$ 必含 $p \equiv 7 \pmod 8$ 奇幂 |
| **`k = 1` 三倍平方窗口** | $a_0' = 3 \lor b_0' = 3$ | **$n > 3 \times 10^{16}$**（$X > 10^8$） | 强制 $12 \mid X$、$3X^2+1 \ne y^3$、$n+1=3X^2$ 必含 $p \equiv 3 \pmod 4,\; p \ge 11$ 奇幂 |
| **剩余一般 `k = 1` / 奇指标核** | $a_0', b_0' \notin \{1, 2, 3\}$ | —（待后续轮次推进） | 无条件强制 **$a_0' \ge 5,\; b_0' \ge 5,\; a_0' b_0' \ge 30$**（最小互素无平方核为 $(5, 6)$） |

---

## 3. 剩余真正数学瓶颈与下一步路线

1. **为什么有限高度穷举 + 局部立方互反律仍不能独自关闭平方端点或一般 `k = 1` 分支**：
   - 即使对 $n = X^2$（$X^2 + 1 = a^3 g^4 i^5$），非纯立方系数 $(g, i)$ 允许任意大的素因子 $p \equiv 1 \pmod 4$（例如首个通过高斯模 9 + 模 $p$ 局部检验的纯 $(3,5)$ 素数 $i = 17$），而 $X^2 + 1 = 17^2 y^3$ 对应全实三次 Thue 方程（或大秩 Mordell 曲线），局部同余无法排除全部无穷多 $(g, i)$。
   - 对于 $n + 1 = X^2$，尽管偶 $X$ 约化为差 2 的奇 3-full 对 $(X-1, X+1)$、奇 $X$ 约化为相邻 3-full 变体 $(m, m+1)$（仅在素数 2 处放宽），但两者在超过 $10^{22}$ 后本质上与原 Erdős 366 问题具有同等深度的 3-full 丢番图难度（受制于有效 ABC / Baker 线性型对数下界）。
2. **最有价值的下一阶段攻关方向**：
   - **方向 A（在 `k = 1` 小核窗口继续结构推进：$a_0' b_0' \ge 30$ 与 $a_0' \in \{5, 6, 7\}$ 的统一 2-adic/3-adic/二次域阻碍）**：将本轮的 `2*X^2 ± 1` / `3*X^2 ± 1` 模 9 + 模 $p$ 互反框架系统推广到 $5X^2 \pm 1,\; 6X^2 \pm 1,\; 7X^2 \pm 1$，同时刻画 $a_0' b_0'$ 的 2-adic 与 3-adic 最小规范 Pell 解结构，进一步抬升剩余 `k = 1` 核的门槛。
   - **方向 B（回到 `k = 3` 第四分支深挖无平方基本核 $D_0 = a_0' b_0'$ 的 Pell 连分数 / 双侧耦合不等式）**：结合 Round 25 的无条件四态分类（$w \ge 10^9$、$d_{a0} d_{b0} > 1.06 \times 10^{10}$ 或 $A_{\max} \ge 19{,}321$）与本轮统一核框架，尝试把 `k = 3` 全部四个分支与 `k = 2` 平方端点纳入同一张全指标障碍表。
   - **方向 C（清理既有项目历史弃用警告并把 Round 23–26 统一注册进总索引）**：整理 `oai_abc_erdos366/` 的少量 `if_pos`/`if_neg` 警告，保持全仓零警告基线，并维护完整的分指标路线图文档。
