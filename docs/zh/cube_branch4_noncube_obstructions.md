# Round 25：`k = 3` 第四分支非纯立方情形的零极小性全阻碍与四态完备分类

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - Round 24 已无条件关闭 `k = 3` 第四分支的纯立方子分支 $w^2 + w + 1 = y^3$；本轮（Round 25）针对剩余**非纯立方子分支**给出**零极小性、零无平方附加假设**的完整结构阻碍与互斥四态分类，但该非纯立方子分支（$w \ge 10^9$ 且满足四态之一）本身**仍然开放**。
> - Round 21–24 既有基线文件（[CubeBranch4PureCubeElimination.lean](../../erdos366_bare/CubeBranch4PureCubeElimination.lean)、[CubeBranch4EisensteinDescent.lean](../../erdos366_bare/CubeBranch4EisensteinDescent.lean)、[EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean) 及 `oai_abc_erdos366/`）**零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [CubeBranch4NonCubeObstructions.lean](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean) | 23,288 行独立单文件，`import Lean` ONLY，零 Mathlib、零 `Real`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`；全量冷编译 `LEAN_EXIT=0`（耗时 `00:03:56.86`，0 错误，0 警告），全部 14 条公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [cube_branch4_noncube_cert.py](../../certs/cube_branch4_noncube_cert.py) | 5 项独立证书全绿（`CERT_EXIT=0`, `PARI_R25_ALL_OK=1`, `ALL_ROUND25_CERTS_PASSED=1`），含 PARI/GP `thue()` 独立交叉验证 |
| **Layer 3 (中文数学与形式化报告)** | [cube_branch4_noncube_obstructions.md](./cube_branch4_noncube_obstructions.md) | 本文件，完整记录 5 个核心数学突破、定理索引与剩余真正障碍 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留，先前全部基线未受破坏 |

---

## 2. 本轮五大数学突破（全部纯整数形式化，零 `hmin`，零 `Squarefree a'/b'`）

在 `k = 3` 第四分支中，任一规范 3-full 相邻见证 $W$ 及三次 Pell 见证 $(d_a, d_b, a', b', \varepsilon)$ 满足：
$$
V' = w(w+1),\qquad 24 \mid V',\qquad 4V'+1 = (2w+1)^2,\qquad V'+1 = w^2+w+1,\qquad 4V'+3 = (2w+1)^2 + 2.
$$

### 突破一：规范无平方 Pell 核约化（彻底消除 `Squarefree a'` / `Squarefree b'` 侧假设）
- **Lean 定理**：[`exists_squarefree_pell_core`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L21126)
- **核心构造**：对任意正整数 $a', b'$ 唯一分解 $a' = c_a^2 a_0',\; b' = c_b^2 b_0'$（其中 $a_0', b_0'$ 无平方），令
  $$
  d_{a0} := c_a d_a,\qquad d_{b0} := c_b d_b,\qquad \varepsilon_0 := \langle \varepsilon.x,\; c_a c_b \varepsilon.y \rangle.
  $$
- **精确同构**：
  1. $a_0' d_{a0}^2 = W.g \cdot W.u$，$b_0' d_{b0}^2 = W.h \cdot W.v$，且 $d_a \mid d_{a0},\; d_b \mid d_{b0}$；
  2. 由 $|W.n_1 - W.n_2| = 1$ 得 $\gcd(a_0', b_0') = 1$，从而 **`Squarefree (a0' * b0')`**（真正的基本 Pell 判别式核）；
  3. 精确保持 $q_{\mathrm{norm}}(a_0' b_0', \varepsilon_0) = 1$、$\varepsilon_0.x = \varepsilon.x = 2V'+1$ 以及三次幂等式 `qpow (a0' * b0') ε0 3`。
- **意义**：Round 23–24 所有需要 `Squarefree a'` / `Squarefree b'` 前提的导体 7 倍放大定理，从此变为**完全无附加前提**。

### 突破二：彻底消除极小反例假设 `hmin`（全高度无条件 $w \ge 10^9$ 与 $1.6 \times 10^{55}$ 高度爆炸）
- **Lean 定理**：
  - [`branch4_unconditional_w_ge_1e9`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L21478)
  - [`branch4_unconditional_billion_explosion`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L21798)
  - [`branch4_unconditional_explicit_abc_kills_billion`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L21899)
- **关键洞察**：审计 Round 23 的 `branch4_minimal_w_ge_1e9` 发现，极小性假设 `hmin` **仅用于一件事**——排除 $27 \mid w(w+1)$（因为对任意素数 $p \ne 3$，$p \mid w(w+1) \implies p^3 \mid w(w+1)$ 已由 $V'(4V'+3)^2$ 是 3-full 与 $\gcd(V', 4V'+3) \mid 3$ 无条件导出！）。
- **纯内核补完**：对 $27 \mid M$ 且 $M \le 999{,}999{,}999 = 27 \times 37{,}037{,}037$，将 $M$ 剥离全部 3 因子写为 $M = 3^e B$（$e \ge 3$，$3 \nmid B$，$B$ 为 3-full，$B \le 37{,}037{,}037$）。此类三元组 $(a,g,i)$ 仅 **804 组**（595 个不同 $B$，对应 **1,829 个** $M = 3^e B \le 999{,}999{,}999$）。通过 3 条纯内核 `by decide` 证书 `cert_r25_27_c1..c3`（复用 `badQuadW` 与 `not3FullLe1e9`）全部排除，合并 Round 23 的 `cert_r23_c1..c4`（处理 $v_3 \in \{1, 2\}$），对**任意** `k = 3` 第四分支见证（**零 `hmin`**）无条件证明：
  $$
  w \ge 10^9,\qquad \max(W.n_1, W.n_2) > 1.6 \times 10^{55},
  $$
  $$
  d_{\max 0} \ge 44{,}722,\qquad d_{\min 0} \ge 25{,}820,\qquad d_{a0} d_{b0} \ge 1{,}154{,}722{,}040,
  $$
  并无条件击杀所有显式 ABC 乘子 $K \le 1{,}587{,}401{,}051$（$\varepsilon = 1/4$）、$K \le 109{,}856{,}054{,}330$（$\varepsilon = 1/5$）与对数根基界 $B \le 1.6 \times 10^{55}$（$\varepsilon = 1/3$）。

### 突破三：艾森斯坦整数模 18 与模 7 立方律，全域整数湮灭表与 $i_0 \ge 43 / 139$ 精确下界
- **Lean 定理**：
  - [`eisenstein_cube_mod18`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22032)
  - [`eisenstein_w_sub_omega_mod18_law`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22054)
  - [`eisenstein_local_obstr_theorem`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22300)
  - [`sq_add_add_one_local_annihilations`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22473)
  - [`branch4_pure_35_i0_floors`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22611)
- **模 18 普适立方律**：在 $\mathbb{Z}[\omega]$（$\omega^2+\omega+1=0$）中，对任意满足 $\gcd(N(\gamma), 6) = 1$ 的 $\gamma$，有
  $$
  \gamma^3 \equiv \pm 1 \pmod{18}
  $$
  （162 个单位元剩余类中仅占 **2 个**！）。因此若 $w - \omega = (u\mu)\gamma^3$（$u \in \{1, \omega, \omega^2\}$），必有 $(u\mu)_b \equiv \pm 1 \pmod{18}$（即 $\{\mu_a, \mu_b, \mu_a - \mu_b\}$ 中至少一个 $\equiv \pm 1 \pmod{18}$，162 类中仅允许 66 类）。
- **模 7 补充立方律**：$(\mathbb{Z}[\omega]/7)^\times \cong C_6 \times C_6$ 中仅有 4 个非零立方（含零共 9/49 个）。当 $p = 31$ 时，$\pi_{31}^2$ 的 3 个单位类中有 2 个被模 18 否决，唯一残留类 $u = \omega^2$ 被**模 7** 彻底否决！
- **全域整数（$\forall w, y \in \mathbb{Z}$）无解表**：通过通用有限盒判定定理 `eisenstein_local_obstr_theorem`（利用 $4p = (2a-b)^2 + 3b^2 \implies |a|, |b| \le B$），一次性无条件证明对全部 $w, y \in \mathbb{Z}$：
  - **17 个素数** $p \in \{7, 13, 19, 31, 37, 61, 67, 103, 109, 127, 151, 163, 181, 193, 199, 211, 241\}$：$w^2 + w + 1 \ne p^2 y^3$；
  - **15 个素数** $p \in \{19, 37, 61, 67, 79, 97, 103, 109, 127, 139, 151, 163, 181, 193, 199\}$：$w^2 + w + 1 \ne p y^3$。
- **纯 $(3, 5)$ 分支 $i_0$ 精确下界**：当 $w^2 + w + 1 = a_0^3 i_0^5$（$i_0$ 无平方，素因子皆 $\equiv 1 \pmod 6$，$w \ge 23$）时：
  1. 小于 $43$ 的全部合法候选为 $\{1, 7, 13, 19, 31, 37\}$ —— $1$ 由 Ljunggren (1942) 排除，其余 5 个由模 18 + 模 7 排除，故无条件强制 **`43 ≤ i0`**！
  2. 若进一步有 $w^2 + w + 1 \equiv 7 \pmod 9$（等价于 $i_0^2 \equiv 7 \pmod 9$），则小于 $139$ 的全部合法候选仅为 $\{13, 31, 67, 103\}$ —— **四者全被模 18 + 模 7 湮灭**，故强制 **`139 ≤ i0`**！

### 突破四：精确 3-adic 模 9 耦合与小侧导体锐化二分法
- **Lean 定理**：
  - [`branch4_3adic_mod9_coupling`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22709)
  - [`branch4_min_side_sharp_3adic_dichotomy`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L22946)
- **模 9 耦合律**：当 $3 \mid w(w+1)$ 时：
  $$
  w^2+w+1 \equiv 1 \pmod 9 \iff 9 \mid V',\qquad w^2+w+1 \equiv 7 \pmod 9 \iff 9 \mid (4V'+3),
  $$
  且 $w^2+w+1 \equiv 1 \text{ 或 } 4 \pmod 9 \implies 9 \nmid (4V'+3)$。
- **小侧无条件锐化二分法**：对任意 `k = 3` 第四分支见证，小侧导体 $d_{\min}$ 必落入以下两者之一：
  - **常规锐态（M1，只要 $w^2+w+1 \equiv 1, 4 \pmod 9$ 或 $3 \mid d_{\min}$ 必成立）**：
    $$
    h_1(4V'+3) \mid 3 j_1 d_{\min}^3,\qquad 4V'+3 \le 3 d_{\min}^4,\qquad d_{\min} \ge 33{,}981,\qquad 4 h_1^4 v_{\min}^3 < 27 d_{\min}^{10}.
    $$
  - **例外 3-adic 态（M2，仅当 $w^2+w+1 \equiv 7 \pmod 9$ 且 $3 \nmid d_{\min}$）**：
    $$
    v_3(V') = 1,\qquad v_3(4V'+3) = 2,\qquad 3 \mid b_{\min},\qquad 3 \mid j_{\min},\qquad 3 \nmid d_{\min},\qquad 3 \nmid h_{\min},\qquad 3 \nmid a_{\min},
    $$
    且因 $3 j_1 \mid j_{\min}$ 将 Round 23 的系数 $729$ 锐化 $9\times$ 至 **`4 * h1^4 * v_min^3 < 81 * d_min^10`**！

### 突破五：Round 25 零极小性无条件四态完备分类主定理
- **Lean 定理**：[`cube_branch4_round25_unconditional_master`](../../erdos366_bare/CubeBranch4NonCubeObstructions.lean#L23126)

对**任意** `k = 3` 第四分支见证 $W$（**零 `hmin`、零 `Squarefree a'/b'`**），首先无条件成立：
$$
w \ge 10^9,\qquad \max(W.n_1, W.n_2) > 1.6 \times 10^{55},\qquad \forall y,\; w^2+w+1 \ne y^3,
$$
并存在规范无平方 Pell 核 $(d_{a0}, d_{b0}, a_0', b_0', \varepsilon_0)$（`Squarefree (a0' * b0')`，`da ∣ da0`，`db ∣ db0`，`da0 * db0 ≥ 1,154,722,040`），且**必落入以下四个互斥完备高阻碍态之一**：

| 状态 | 数学特征 | 导体与高度阻碍下界 | 判别式 / 规范参数下界 |
| :--- | :--- | :--- | :--- |
| **Regime 4A-Sharp** | 大侧触发 7× 放大 + 小侧常规锐态 | $d_{\max 0} \ge 313{,}050$，$d_{\min 0} \ge 33{,}981$，**$d_{a0} d_{b0} \ge 10{,}637{,}752{,}050$（$> 1.063 \times 10^{10}$）** | $w \ge 10^9$，$\max(n_1, n_2) > 1.6 \times 10^{55}$ |
| **Regime 4A-3adic** | 大侧触发 7× 放大 + 小侧例外 3-adic 态 | $d_{\max 0} \ge 313{,}050$，**$d_{a0} d_{b0} \ge 8{,}082{,}951{,}000$（$> 8.082 \times 10^9$）** | $v_3(4V'+3) = 2$，$3 \mid b_{\min 0}$，$3 \nmid d_{\min 0}$，$w^2+w+1 \equiv 7 \pmod 9$ |
| **Regime 4B-Sharp** | 纯 $(3,5)$ 态（$w^2+w+1 = a_0^3 i_0^5$）+ 小侧常规锐态 | $d_{\min 0} \ge 33{,}981$，**$d_{a0} d_{b0} \ge 1{,}519{,}698{,}282$（$> 1.519 \times 10^9$）** | **$i_0 \ge 43$**，$a_0 i_0 \mid a_{\max 0}$，**$a_{\max 0} \ge 43$**，**$A_{\max} \ge 1{,}849$** |
| **Regime 4B-3adic** | 纯 $(3,5)$ 态 + 小侧例外 3-adic 态 | $d_{a0} d_{b0} \ge 1{,}154{,}722{,}040$，$4 h_1^4 v_{\min}^3 < 81 d_{\min 0}^{10}$ | **$i_0 \ge 139$**，**$a_{\max 0} \ge 139$**，**$A_{\max} \ge 19{,}321$**，**$a_0' b_0' \ge 417$**，$3 \mid b_{\min 0}$ |

---

## 3. 剩余真正数学瓶颈与下一步路线

1. **为什么局部同余与秩 0 下降无法独自关闭一般非纯立方分支**：
   - PARI/GP 2.19.1 探测表明，所有关联椭圆曲线 $E_D : Y^2 = X^3 - 48 D^2$（$D = 1, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 91, 97, 139, \dots$）的根数皆为 $-1$（解析秩 $\ge 1$），故常规 3-同源秩 0 下降不适用。
   - 对于 $i_0 \in \{43, 73, 79, 97, 139, \dots\}$，虽然 PARI/GP `thue()` 确认对应单个三次 Thue 方程皆无整数解，但它们均通过全部小素数局部检验（无局部阻碍），且对应全实三次环单位秩为 2（2 个指数、仅 1 个零坐标方程），无法直接套用 Round 24 的 1-指数 7-adic Skolem 方法；更本质地，$i_0$ 可以任意大（无穷多素数与无平方乘积）。
2. **最有价值的下一阶段攻关方向**：
   - **方向 A（双侧耦合提升 / 消除 `k = 1` 与 Euler 1738 平方端点分支）**：在 `k = 3` 第四分支已推进至无条件四态完备分类（$w \ge 10^9$、导体 $\ge 10^{10}$ 或 $A_{\max} \ge 19{,}321$）的基础上，转向完成第二优先级的 Euler 1738 型平方端点分支与 `k = 1` 窗口的形式化关闭，以推进全指标分类闭环。
   - **方向 B（在 `k = 3` 第四分支继续深挖 Pell 基本解 / 导体结构）**：利用本轮得到的无平方基本判别式核 $D_0 = a_0' b_0'$（尤其 Regime 4B 中 $a_0 i_0 \mid a_{\max 0}$ 且 $\gcd(w^2+w+1, d_{\max 0}) = 1$），研究 Pell 基本单位 $\varepsilon_0 = (2w^2+2w+1) + y_0\sqrt{a_0' b_0'}$ 的连分数/丢番图结构，探索能否将大侧与小侧的 $w^2+w+1$、$(2w+1)^2+2$ 约束统一为更强的跨侧不等式或显式 Baker/Thue 高度界。
