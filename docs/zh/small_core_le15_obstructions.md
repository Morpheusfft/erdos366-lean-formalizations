# Round 28：`k = 1` 小核窗口 $a_0', b_0' \in \{10, 11, 13, 14, 15\}$ 的 $h = 4$ / 分裂-2 无理想下降、立方互反律与零极小性全阻碍

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 28）一次性攻克 `k = 1` 规范无平方 Pell 核的接下来**五个**最小窗口 **$a_0', b_0' \in \{10, 11, 13, 14, 15\}$**（$10X^2 \pm 1$、$11X^2 \pm 1$、$13X^2 \pm 1$、$14X^2 \pm 1$、$15X^2 \pm 1$），在**零极小性假设 `hmin`** 下完成统一非 UFD 类数 $h \in \{2, 4\}$（$\mathbb{Z}[\sqrt{-10}], \mathbb{Z}[\sqrt{-13}], \mathbb{Z}[\sqrt{-14}]$）与 $h \in \{1, 2\}$ 分裂-2（$\mathbb{Z}[\frac{1+\sqrt{-11}}{2}], \mathbb{Z}[\frac{1+\sqrt{-15}}{2}]$）纯整数无理想下降、纯立方全排除、模 9 + 模 $p$ 三次互反全域湮灭（共 **74 组**素数幂乘子）及纯内核高度下界（$10^{17}$、$11\times 10^{16}$、$13\times 10^{16}$、$14\times 10^{16}$、$15\times 10^{16}$），并将剩余一般 `k = 1` 规范无平方 Pell 核无条件推高至 **$a_0' \ge 17,\; b_0' \ge 17,\; a_0' b_0' \ge 323$**（自动跳过非无平方的 $12, 16, 18$，最小剩余互素无平方对为 $(17, 19)$）；但五个窗口各自的高高度区域及剩余一般核 $a_0' b_0' \ge 323$ **仍然开放**。
> - Round 21–27 既有基线文件及 `oai_abc_erdos366/upstream_oai/` **零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [SmallCoreLe15Obstructions.lean](../../erdos366_bare/SmallCoreLe15Obstructions.lean) | 19,719 行独立单文件（1,185,140 字节），`import Lean` ONLY，零 Mathlib、零 `Real`/`Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、**153 条**本轮纯内核 `by decide` 证书（16 条素数覆盖/模 9/互反证书 + 137 条高度穷举证书，全部在默认心跳内）；全量冷编译 **`R28_STANDALONE_EXIT=0`**（耗时 `00:10:27.48`，**0 错误，0 警告**），全部 **30 条**公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [small_core_le15_obstructions_cert.py](../../certs/small_core_le15_obstructions_cert.py) | 独立证书全绿（`R28_CERT2_EXIT=0`, `PARI_R28_THUE_CHECKED=74`, `PARI_R28_ALL_OK=1`, `ALL_ROUND28_CERTS_PASSED=1`），含 PARI/GP 2.19.1 `bnfinit` 类数验证、全部 5 窗口共 38,896 候选 $X \le 10^8$ 独立核验与全部 **74 条三次 Thue 方程 `thue()` 零解交叉验证** |
| **Layer 3 (中文数学与形式化报告)** | [small_core_le15_obstructions.md](./small_core_le15_obstructions.md) | 本文件，完整记录 5 个核心数学与形式化突破、30 条主定理行号索引与剩余真正瓶颈 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留；Round 21–27 独立基线与 `oai_abc_erdos366/upstream_oai/` 零改动 |

---

## 2. 本轮五大数学与形式化突破（全部纯整数形式化，零 `hmin`）

### 突破一：单引擎纯内核非 3-full 判定（129 个已证素数直达 $15 \times 10^{16} + 1$）
- **Lean 定理**：[`not3FullLe15e16_sound`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L14684)
- **原理与验证**：在既有 `primesPart1`（$2\text{--}269$）与 `primesPart2`（$271\text{--}619$）后追加 15 个素数 `primesPart2c = [631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]`，经纯内核证书 `cert_covers_part2c` 证毕区间 $[631, 732]$ 内完整覆盖（共 **129 个**已证素数）。因 $733^6 = 155{,}104{,}303{,}499{,}468{,}569 > 15 \times 10^{16} + 1$，剥离这 129 个素数后的任意 3-full 余数必退化为 $q^3, q^4, q^5$（$q \ge 733$），仅靠单一快速引擎即可覆盖全部五个窗口直到 $X = 10^8$。

### 突破二：首个纯整数无理想类数 4 引擎——统一 $\mathbb{Z}[\sqrt{-10}], \mathbb{Z}[\sqrt{-13}], \mathbb{Z}[\sqrt{-14}]$（$h \in \{2, 4\},\; \gcd(h, 3) = 1$）
- **Lean 定理**：
  - [`ten_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15727)（全部偶 $X \ge 1$，无条件 $10X^2 + 1 \ne y^3$）
  - [`thirteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15732)（全部偶 $X \ge 1$，无条件 $13X^2 + 1 \ne y^3$）
  - [`fourteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15737)（全部偶 $X \ge 1$，无条件 $14X^2 + 1 \ne y^3$）
  - [`z10_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15885)（$(\mathbb{Z}[\sqrt{-10}]/9)^\times$：8/72 立方类）
  - [`z13_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15899)（$(\mathbb{Z}[\sqrt{-13}]/9)^\times$：8/72 立方类）
  - [`z14_cube_mod9_all`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15913)（$\mathbb{Z}[\sqrt{-14}]/9$ **全域 81 元**立方律——仅占 **9 个类**，**同时覆盖 $3 \mid N(\gamma)$**！）
  - [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16201)（统一 $h \in \{2, 4\}$ 模 9 + 模 $p$ 三次互反总判据）
  - [`ten_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16428)（7 组 $p^2 y^3$ + 4 组 $p y^3$ = **11 组**）
  - [`thirteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16460)（5 组 $p^2 y^3$ + 6 组 $p y^3$ = **11 组**）
  - [`fourteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16492)（3 组 $p^2 y^3$ + 4 组 $p y^3$ = **7 组**）
- **纯整数 $h = 4$ 关键机制（零 Dedekind 理想、零 Minkowski 凸体）**：
  - $\mathbb{Z}[\sqrt{-14}]$ 类数 $h = 4$（$\mathrm{Cl} \cong \mathbb{Z}/4\mathbb{Z}$），单次约化下降后余范数可落入 $m \in \{1, 2, 3\}$（如 $N(2 \pm \sqrt{-14}) = 18 = 2 \cdot 3^2$），无法像 $h = 2$ 那样直接通过平方消除 2-因子。
  - 我们建立统一的单素数四次幂提升（`zd_single_prime_fourth` + `zd_build_fourth`）：对任意奇素数 $p \mid y$，约化下降得 $N(\gamma_0) \in \{p, 2p, 3p\}$：
    - 若 $N(\gamma_0) = p$，直接取 $\gamma_0^4$（范数 $p^4$）；
    - 若 $N(\gamma_0) = 2p$，利用 $2 \mid \gamma_0^2$ 一次得范数 $p^2$ 再平方得范数 $p^4$；
    - 若 $N(\gamma_0) = 3p$（仅 $d = 14$ 出现），若 $p = 3$ 直接显式给出 $5 \pm 2\sqrt{-14}$（范数 $81 = 3^4$），若 $p \ne 3$ 则配对 norm-18 元素 $2 - s\sqrt{-14}$ 令 $\alpha = \gamma_0^2 \cdot (2 - s\sqrt{-14}) / 9$（范数 $2p^2$），再平方除 4 得范数 $p^4$！
  - 沿 $y$ 的素因子做强归纳并结合乘积同余恒等式，统一构造 $\delta \in \mathbb{Z}[\sqrt{-d}]$ 使 $N(\delta) = y^4$、$y^3 \mid (\delta_a - r\delta_b)$ 且 $\gcd(\delta_a + r\delta_b, y) = 1$；再令 $\eta = (\delta \bar{\beta}) / y^3$ 得 $N(\eta) = y$，由单位群仅 $\{\pm 1\}$ 一步导出 $\beta = (\pm \eta)^3$！
- **模 $p$ 全域湮灭素数列表（全部偶 $X \in \mathbb{Z}$、全部 $y \in \mathbb{Z}$）**：
  - **$10X^2 + 1$**：$p^2 y^3$ 禁止 $\{11, 41, 59, 131, 139, 211, 241\}$；$p y^3$ 禁止 $\{19, 139, 241, 281\}$；
  - **$13X^2 + 1$**：$p^2 y^3$ 禁止 $\{61, 113, 157, 181, 257\}$；$p y^3$ 禁止 $\{29, 61, 101, 157, 173, 277\}$；
  - **$14X^2 + 1$**：$p^2 y^3$ 禁止 $\{151, 281, 487\}$；$p y^3$ 禁止 $\{23, 137, 151, 239\}$（凭借 `z14_cube_mod9_all` 全 81 类覆盖，**同时对 $3 \mid y$ 成立**！）。

### 突破三：统一 $h = 1$ 与分裂-2 $h = 2$ 引擎——$\mathbb{Z}[\frac{1+\sqrt{-11}}{2}]$ 与 $\mathbb{Z}[\frac{1+\sqrt{-15}}{2}]$
- **Lean 定理**：
  - [`eleven_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17057)（对**全部正整数 $X \ge 1$，偶奇全覆**！因奇 $X$ 时 $11X^2 + 1 \equiv 4 \pmod 8 \ne y^3$）
  - [`fifteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17085)（全部偶 $X \ge 1$，无条件 $15X^2 + 1 \ne y^3$）
  - [`w11_cube_mod9_all`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17195)（$\mathbb{Z}[\omega_{11}]/9$ **全域 81 元**立方律——仅占 **9 个类**，覆盖 $3 \mid N(\gamma)$！）
  - [`w15_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17208)（$(\mathbb{Z}[\omega_{15}]/9)^\times$：6/54 立方类）
  - [`wc_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17486)（统一 $\mathbb{Z}[\omega_{11}], \mathbb{Z}[\omega_{15}]$ 模 9 + 模 $p$ 三次互反总判据）
  - [`eleven_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17731)（12 组 $p^2 y^3$ + 13 组 $p y^3$ = **25 组**，含 **$9 y^3$ 与 $5 y^3$**！）
  - [`fifteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17783)（11 组 $p^2 y^3$ + 9 组 $p y^3$ = **20 组** + 模 9 筛 $3 \mid X$）
- **分裂-2 纯整数技巧（`w15_split2_div4`）**：
  - 在 $\mathbb{Z}[\omega_{15}]$（$\omega_{15}^2 - \omega_{15} + 4 = 0,\; h = 2$）中，素数 $2$ 分裂为 $\mathfrak{p}_2 \bar{\mathfrak{p}}_2$（非主理想），故当约化下降得到 $N(\gamma_0) = 2y$ 时，$\gamma_0^2$ **未必**被 $2$ 整除！
  - 通过精确配对同范数元素 $u = \text{if } 2 \mid \gamma_{0,a} \text{ then } 1 - \omega_{15} \text{ else } \omega_{15}$（$N(u) = 4$），恒有 $4 \mid (\gamma_0^2 \cdot u)$，从而 $\delta = (\gamma_0^2 \cdot u)/4$ 精确满足 $N(\delta) = y^2$ 且保同余，零理想完成 $h = 2$ 分裂-2 环的立方下降！
- **模 $p$ 全域湮灭素数列表（全部偶 $X \in \mathbb{Z}$、全部 $y \in \mathbb{Z}$）**：
  - **$11X^2 + 1$**：$p^2 y^3$ 禁止 **12 组** $\{3, 23, 31, 47, 67, 97, 137, 163, 181, 191, 229, 257\}$（含 $9 y^3$！）；$p y^3$ 禁止 **13 组** $\{5, 31, 37, 59, 67, 97, 103, 113, 157, 181, 199, 223, 229\}$（含 $5 y^3$！）；
  - **$15X^2 + 1$**：$p^2 y^3$ 禁止 **11 组** $\{19, 61, 79, 109, 139, 151, 181, 199, 211, 241, 271\}$；$p y^3$ 禁止 **9 组** $\{19, 31, 109, 139, 151, 181, 211, 229, 271\}$；外加 $3 \mid X \implies 15X^2 + 1 \ne A y^3$（$\forall A \not\equiv \pm 1 \pmod 9$）。
  - 五个二次域合计无条件湮灭 **74 组素数幂乘子**，且全部 74 条对应三次 Thue 方程已获 PARI/GP 2.19.1 `thue()` 独立零解交叉验证。

### 突破四：五个小核窗口的零极小性结构阻碍与 137 条纯内核 $X > 10^8$ 全穷举（38,896 候选）
通过 3 套多态纯内核检查器（`checkTwoQSq` 覆 $d \in \{10, 14\}$、`checkPrime4Sq` 覆 $d \in \{11, 13\}$、`check15Sq` 覆 $d = 15$）与 **137 条**默认心跳安全 `by decide` 证书（单条证书严格 $\le 414$ 个活跃候选），在零 `hmin` 下完成全部五个窗口的 $X \le 10^8$ 穷举：

| 小核窗口（零 `hmin`） | 强制定理模数 | 穷举候选数（$X \le 10^8$） | 证书条数 | 无条件高度下界 | 击杀显式 ABC 界（$1/4$ / $1/5$） | $-1$ 侧结构阻碍与 $+1$ 侧代数湮灭 |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **`10*X² ± 1`** | $10 \mid X$ | 11,008 | 38 | $n > 10^{17}$ | $K_4 \le 681,\; K_5 \le 2{,}511$ | $n \equiv 39 \pmod{40}$、$p \equiv 3 \pmod 4$ 奇幂；$\mathbb{Z}[\sqrt{-10}]$（$h=2$）湮灭 7+4 = **11 组** |
| **`11*X² ± 1`** | $44 \mid X$ | 4,921 | 18 | $n > 11 \times 10^{16}$ | $K_4 \le 692,\; K_5 \le 2{,}560$ | $n \equiv 43 \pmod{44}$、**$p \ge 7$（$343 \mid n$）**；$\mathbb{Z}[\omega_{11}]$（$h=1$）全 $X$ 禁立方 + 12+13 = **25 组** |
| **`13*X² ± 1`** | $52 \mid X$ | 4,457 | 15 | $n > 13 \times 10^{16}$ | $K_4 \le 711,\; K_5 \le 2{,}647$ | $n \equiv 51 \pmod{52}$、$p \equiv 3 \pmod 4$ 奇幂；$\mathbb{Z}[\sqrt{-13}]$（$h=2$）湮灭 5+6 = **11 组** |
| **`14*X² ± 1`** | $14 \mid X$ | 9,120 | 33 | $n > 14 \times 10^{16}$ | $K_4 \le 720,\; K_5 \le 2{,}686$ | $n \equiv 55 \pmod{56}$、**$p \ge 11$（$1{,}331 \mid n$）**；$\mathbb{Z}[\sqrt{-14}]$（$h=4$）全 81 模 9 + 3+4 = **7 组** |
| **`15*X² ± 1`** | $15 \mid X$（$-1$ 侧 $60 \mid X$） | 9,390（偶奇全覆） | 33 | $n > 15 \times 10^{16}$ | $K_4 \le 728,\; K_5 \le 2{,}724$ | $n \equiv 59 \pmod{60}$、**$p \ge 7$（$343 \mid n$）**；$\mathbb{Z}[\omega_{15}]$（$h=2$ 分裂-2）湮灭 11+9 = **20 组** + 模 9 筛 |
| **合计** | 5 个窗口 | **38,896** | **137** | **$10\text{--}15 \times 10^{16}$** | **$K_4 \le 728,\; K_5 \le 2{,}724$** | **74 组**素数幂乘子全高度湮灭 |

### 突破五：Round 28 统一零极小性主定理——将剩余一般 `k = 1` Pell 核推高至 $a_0', b_0' \ge 17,\; a_0' b_0' \ge 323$
- **Lean 定理**：
  - [`exists_squarefree_pell_core`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L14323)
  - [`round28_small_core_le15_master`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19566)

对**任意**规范 3-full 相邻见证 $W$（**零 `hmin`**），在排除平方端点 $\{1\}$ 及 Round 26–28 全部小核 $\{2, 3, 5, 6, 7, 10, 11, 13, 14, 15\}$ 后，由于 $4, 8, 9, 12, 16, 18$ 均非无平方，无平方互素核 $(a_0', b_0')$ 自动跳过 $\{16, 18\}$，无条件强制：
$$
17 \le a_0',\qquad 17 \le b_0',\qquad 323 \le a_0' b_0'
$$
（最小剩余互素无平方核对为 $(17, 19)$，乘积 $323$，较 Round 26 的 $30$ 抬升 **$10.77\times$**、较 Round 27 的 $110$ 抬升 **$2.94\times$**！）。

---

## 3. 30 条公开主定理完整行号与公理审计索引

全部 30 条定理在 [SmallCoreLe15Obstructions.lean](../../erdos366_bare/SmallCoreLe15Obstructions.lean) 中均已执行 `#print axioms`，依赖严格为 `[propext, Classical.choice, Quot.sound]`：

1. [`exists_squarefree_pell_core`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L14323)
2. [`not3FullLe15e16_sound`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L14684)
3. [`ten_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15727)
4. [`thirteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15732)
5. [`fourteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15737)
6. [`z10_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15885)
7. [`z13_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15899)
8. [`z14_cube_mod9_all`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L15913)
9. [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16201)
10. [`ten_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16428)
11. [`thirteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16460)
12. [`fourteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L16492)
13. [`eleven_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17057)
14. [`fifteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17085)
15. [`w11_cube_mod9_all`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17195)
16. [`w15_cube_mod9`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17208)
17. [`wc_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17486)
18. [`eleven_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17731)
19. [`fifteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L17783)
20. [`ten_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18413)
21. [`ten_times_square_unconditional_gt_1e17`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18487)
22. [`eleven_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18631)
23. [`eleven_times_square_unconditional_gt_11e16`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18710)
24. [`thirteen_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18843)
25. [`thirteen_times_square_unconditional_gt_13e16`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L18911)
26. [`fourteen_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19040)
27. [`fourteen_times_square_unconditional_gt_14e16`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19118)
28. [`fifteen_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19254)
29. [`fifteen_times_square_unconditional_gt_15e16`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19346)
30. [`round28_small_core_le15_master`](../../erdos366_bare/SmallCoreLe15Obstructions.lean#L19566)

---

## 4. 剩余真正数学障碍与后续推进建议

1. **首个类数被 3 整除的临界核将在 $d = 23$（$h(\mathbb{Q}(\sqrt{-23})) = 3$）出现**：在接下来的无平方小核中，$d \in \{17, 19, 21, 22\}$ 仍满足 $\gcd(h, 3) = 1$（$h(-17)=4, h(-19)=1, h(-21)=4, h(-22)=2$），而 $d = 23$ 首次出现 $3 \mid h(\mathbb{Q}(\sqrt{-23}))$，纯立方与三次互反下降将需要独立的 3-类群障碍处理。
2. **奇 $X$ 在 $15X^2 + 1$ 侧的代数结构**：本轮纯内核穷举已完整覆盖 $15X^2 + 1$ 的偶 $X$ 与奇 $X$ 直至 $X > 10^8$（$n > 15 \times 10^{16}$），而奇 $X$ 对应的代数剥离需在 $\mathbb{Z}[\omega_{15}]$ 中分离范数为 $8$ 的非主理想 $\mathfrak{p}_2^3$，可作为后续专题。
3. **后续最高结构收益推进路线**：
   - **路线 A（继续推进 `k = 3` 全四分支统一化与高奇指标 $k \ge 5$ 结构阻碍）**：在已有 `k = 3` 第四分支（Rounds 23–25）、全部 `k = 2`（Round 26）与 `k = 1` 小核 $a_0', b_0' \le 15$（Rounds 26–28）之上，系统处理 `k = 3` 前三分支（$V' \in \{w^2-1,\; w^2,\; w^2+1\}$ 类结构与 Pell 三次方程）以及奇指标 $k = 5, 7$ 的无条件大高度/导体阻碍。
   - **路线 B（攻克 $a_0', b_0' \in \{17, 19, 21, 22\}$ 并直面首个 $3 \mid h$ 临界点 $d = 23$）**：沿用本轮 $h \in \{1, 2, 4\}$ 引擎继续将剩余 `k = 1` 核推至 $a_0', b_0' \ge 23,\; a_0' b_0' \ge 598$（最小互素对 $(23, 26)$），或先对 $d = 23$ 开展 $3 \mid h$ 局部/类域论专项分析。
