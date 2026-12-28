# Round 27：`k = 1` 小核窗口 $a_0', b_0' \in \{5, 6, 7\}$ 的非 UFD 类数 2 下降、立方互反律与零极小性全阻碍

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 27）针对 `k = 1` 规范无平方 Pell 核的后三个最小窗口 **$a_0', b_0' \in \{5, 6, 7\}$**（$5X^2 \pm 1$、$6X^2 \pm 1$、$7X^2 \pm 1$），在**零极小性假设 `hmin`** 下给出了完整的非 UFD 类数 2（$\mathbb{Z}[\sqrt{-5}], \mathbb{Z}[\sqrt{-6}]$）与欧几里得 UFD（$\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$）纯整数下降、纯立方全排除、模 9 + 模 $p$ 三次互反全域湮灭（共 57 组素数幂乘子）及纯内核高度下界（$5 \times 10^{16}$、$6 \times 10^{16}$、$7 \times 10^{16}$），并将剩余一般 `k = 1` 规范无平方 Pell 核无条件推高至 **$a_0' \ge 10,\; b_0' \ge 10,\; a_0' b_0' \ge 110$**；但三个窗口各自的高高度区域及剩余一般核 $a_0' b_0' \ge 110$ **仍然开放**。
> - Round 21–26 既有基线文件及 `oai_abc_erdos366/upstream_oai/` **零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [SmallCoreLe7Obstructions.lean](../../erdos366_bare/SmallCoreLe7Obstructions.lean) | 18,467 行独立单文件（1,097,935 字节），`import Lean` ONLY，零 Mathlib、零 `Real`/`Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、92 条本轮纯内核 `by decide` 证书（8 条代数/互反证书 + 84 条高度穷举证书，全部在默认心跳内）；全量冷编译 **`R27_STANDALONE_EXIT=0`**（耗时 `00:10:02.65`，**0 错误，0 警告**），全部 **21 条**公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [small_core_le7_obstructions_cert.py](../../certs/small_core_le7_obstructions_cert.py) | 5 项独立证书全绿（`R27_CERT2_EXIT=0`, `PARI_R27_ALL_OK=1`, `ALL_ROUND27_CERTS_PASSED=1`），含 PARI/GP 2.19.1 `bnfinit` 类数验证、Mordell 曲线 `ellanalyticrank` 及全部 **57 条三次 Thue 方程 `thue()` 零解交叉验证** |
| **Layer 3 (中文数学与形式化报告)** | [small_core_le7_obstructions.md](./small_core_le7_obstructions.md) | 本文件，完整记录 5 个核心数学与形式化突破、21 条主定理行号索引与剩余真正瓶颈 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留；Round 21–26 独立基线与 `oai_abc_erdos366/upstream_oai/` 零改动 |

---

## 2. 本轮五大数学与形式化突破（全部纯整数形式化，零 `hmin`）

### 突破一：双档纯内核非 3-full 判定引擎（仅增 2 个素数覆盖 $7 \times 10^{16} + 1$）
- **Lean 定理**：
  - [`not3FullLe6e16_sound`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14660)（$m \le 6 \times 10^{16} + 1$，114 个已证素数 $2\text{--}619$，$631^6 = 63{,}121{,}332{,}085{,}847{,}281 > 6 \times 10^{16} + 1$）
  - [`not3FullLe7e16_sound`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14728)（$m \le 7 \times 10^{16} + 1$，仅在 114 个素数后追加 `[631, 641]` 共 116 个已证素数，$643^6 = 70{,}675{,}003{,}317{,}157{,}849 > 7 \times 10^{16} + 1$）
- **工程意义**：以几乎与 `not3FullLe6e16` 相同的纯内核判定速度，同时覆盖 $5X^2 \pm 1$、$6X^2 \pm 1$ 与 $7X^2 \pm 1$ 三个窗口直至 $X = 10^8$ 的全部候选。

### 突破二：多态非 UFD 类数 2 纯整数同余下降引擎（$\mathbb{Z}[\sqrt{-5}]$ 与 $\mathbb{Z}[\sqrt{-6}]$，零 Dedekind 理想、零 Minkowski 几何）
- **Lean 定理**：
  - [`five_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15470)（对全部偶 $X \ge 1$，无条件 $5X^2 + 1 \ne y^3$）
  - [`six_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15475)（对全部偶 $X \ge 1$，无条件 $6X^2 + 1 \ne y^3$）
  - [`z5_cube_mod9_all`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15587)（$\mathbb{Z}[\sqrt{-5}]/9$ 全域 81 元立方律——仅占 **9 个类**，**同时覆盖 $3 \mid N(\gamma)$**！）
  - [`z6_cube_mod9`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15600)（$(\mathbb{Z}[\sqrt{-6}]/9)^\times$ 54 单位元立方律——仅占 **6 个类**）
  - [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15877)（多态类数 2 模 9 + 模 $p$ 三次互反总判据）
  - [`five_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16117)
  - [`six_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16152)
- **纯整数无理想类数 2 下降原理**：
  - $\mathbb{Z}[\sqrt{-5}]$ 与 $\mathbb{Z}[\sqrt{-6}]$ 均非 UFD，类数 $h = 2$；因 $\gcd(h, 3) = 1$，本原范数立方必为环中某元素的立方。为在零 Mathlib 下彻底绕开理想唯一分解与 Minkowski 凸体定理，我们利用 $4 \nmid (r'^2 + d)$（$d \in \{5, 6\}$），以纯强归纳证明：对任意满足 $m \mid (r^2 + d)$ 的 $m \ge 1$，均存在 $\gamma_0 \in \mathbb{Z}[\sqrt{-d}]$ 使 $N(\gamma_0) \in \{m, 2m\}$ 且 $m \mid (\gamma_{0,a} - r\gamma_{0,b})$。
  - 当 $N(\gamma_0) = 2y$ 时，$\gamma_0^2$ 必被 $2$ 整除，从而 $\delta = \gamma_0^2 / 2$ 满足 $N(\delta) = y^2$ 且 $y^2 \mid (\delta_a - r_1 \delta_b)$；再令 $\eta = (\beta \bar{\delta})/y^2$ 得 $N(\eta) = y$，结合精确三次多项式恒等式
    $$
    (a^3 - 3dab^2) - r_1(3a^2b - db^3) = (a - r_1 b)^3 - 3(r_1^2 + d)b^2(a - r_1 b) - 2r_1(r_1^2 + d)b^3
    $$
    即得 $y^3 \mid ((\eta^3)_a - r_1 (\eta^3)_b)$，进而 $\beta / \eta^3$ 范数为 $1$（单位仅 $\{\pm 1\}$），直接导出 $\beta = (\pm \eta)^3$！
- **关键细节（$3 \mid y$ 陷阱的彻底堵漏）**：与 $6X^2 + 1 \equiv 1 \pmod 3$ 和 $7X^2 + 1 \equiv X^2 + 1 \not\equiv 0 \pmod 3$ 不同，$5X^2 + 1$ 可被 $3$ 整除（如 $5 \cdot 4^2 + 1 = 81$）。因此 $\mathbb{Z}[\sqrt{-5}]$ 必须采用覆盖**全部 81 个剩余类**（含 $3 \mid N(\gamma)$）的通用模 9 立方集合（9/81），从而对**全部偶整数 $X \in \mathbb{Z}$ 与全部整数 $y \in \mathbb{Z}$**（无论 $3 \mid y$ 与否）无条件湮灭：
  - **$5X^2 + 1$**：$p^2 y^3$ 禁止 **6 个素数** $\{29, 61, 181, 229, 241, 281\}$；$p y^3$ 禁止 **6 个素数** $\{41, 61, 101, 149, 229, 241\}$；
  - **$6X^2 + 1$**：$p^2 y^3$ 禁止 **13 个素数** $\{7, 31, 73, 79, 97, 103, 127, 151, 193, 199, 223, 241, 271\}$；$p y^3$ 禁止 **10 个素数** $\{31, 73, 79, 103, 127, 193, 199, 223, 241, 271\}$；外加 $3 \mid X \implies 6X^2 + 1 \ne A y^3$（$\forall A \not\equiv \pm 1 \pmod 9$）。

### 突破三：欧几里得 UFD 环 $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$（$h = 1$）纯整数同余下降与立方互反
- **Lean 定理**：
  - [`seven_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16465)（对全部偶 $X \ge 1$，无条件 $7X^2 + 1 \ne y^3$）
  - [`w7_cube_mod9`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16619)（$(\mathbb{Z}[\omega_7]/9)^\times$ 72 单位元立方律——仅占 **8 个类**）
  - [`w7_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16872)（$\mathbb{Z}[\omega_7]$ 模 9 + 模 $p$ 三次互反总判据）
  - [`seven_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17101)
- **核心推导**：
  - 记 $\omega_7 = \frac{1 + \sqrt{-7}}{2}$，满足 $\omega_7^2 - \omega_7 + 2 = 0$，元素 $(1 - X) + 2X\omega_7$ 之范数为 $7X^2 + 1$。
  - 借助 $4(r'^2 + r' + 2) = (2r' + 1)^2 + 7 < 4m^2$（$m \ge 3$）及 $m = 2$ 显式构造 $\omega_7, 1 - \omega_7$，直接建立纯整数同余下降 `w7_h1_descent` 与精确三次恒等式，导出 $\beta = \gamma^3$。
  - 纯立方方程化为实部比较 $(2a + b)(a^2 + ab - 5b^2) = 2$，仅存在平凡解 $(a, b) = (1, 0)$（对应 $X = 0$），无条件关闭全部偶 $X \ge 1$ 之 $7X^2 + 1 = y^3$。
  - 模 9 + 模 $p$ 三次互反律对**全部偶整数 $X \in \mathbb{Z}$ 与全部整数 $y \in \mathbb{Z}$**无条件湮灭：$p^2 y^3$ 禁止 **10 个素数** $\{29, 37, 43, 67, 79, 109, 113, 149, 151, 193\}$；$p y^3$ 禁止 **12 个素数** $\{11, 23, 37, 43, 67, 79, 109, 137, 151, 163, 191, 193\}$（三个环合计无条件湮灭 **57 组素数幂乘子**，且全部 57 条对应三次 Thue 方程已获 PARI/GP 2.19.1 `thue()` 独立零解交叉验证）。

### 突破四：三个小核窗口的零极小性结构阻碍与 84 条纯内核 $X > 10^8$ 全穷举
- **五倍平方窗口（$a_0' = 5 \lor b_0' = 5$）**：
  - [`five_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17265)：模 8 奇偶检验强制双侧均满足 **`20 ∣ X`**；$n = 5X^2 \implies n+1 \ne y^3$；$n + 1 = 5X^2 \implies n \equiv 19 \pmod{20}$、禁一切偶次幂，且必含 $p \equiv 3 \pmod 4,\; p \ge 11$ 使 $p^3 \mid n,\; 2 \nmid v_p(n)$。
  - [`five_times_square_unconditional_gt_5e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17439)：20 条纯内核证书（`cert_r27_5sq_1a..4`）穷举全部 **7,743 个**候选 $X \le 10^8$，无条件证明 **$10^8 < X$ 且 $5 \times 10^{16} < n$**，击杀显式 ABC 界 $B \le 5 \times 10^{16}$（$1/3$）、$K \le 606$（$1/4$）、$K \le 2{,}186$（$1/5$）。
- **六倍平方窗口（$a_0' = 6 \lor b_0' = 6$）**：
  - [`six_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17629)：强制 **`6 ∣ X`**；$n = 6X^2 \implies n+1 \ne y^3$；$n + 1 = 6X^2 \implies n \equiv 23 \pmod{24}$、禁一切偶次幂，且因 $6X^2 - 1 \not\equiv 0 \pmod{3, 7, 11}$，必含 **$p \equiv 3 \pmod 4,\; p \ge 19$**（即 **$6{,}859 = 19^3 \mid n$**！）且 $2 \nmid v_p(n)$。
  - [`six_times_square_unconditional_gt_6e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17799)：36 条纯内核证书（`cert_r27_6sq_1a1..4`）穷举全部 **14,226 个**候选 $X \le 10^8$，无条件证明 **$10^8 < X$ 且 $6 \times 10^{16} < n$**，击杀显式 ABC 界 $B \le 6 \times 10^{16}$（$1/3$）、$K \le 625$（$1/4$）、$K \le 2{,}267$（$1/5$）。
- **七倍平方窗口（$a_0' = 7 \lor b_0' = 7$）**：
  - [`seven_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18010)：强制 **`7 ∣ X`**；偶 $X$ 时 $7X^2 + 1 \ne y^3$；$n + 1 = 7X^2$ 强制 **`28 ∣ X`**、$n \equiv 27 \pmod{28}$、禁一切偶次幂且必含 $p \equiv 3 \pmod 4$ 奇幂整除 $n$。
  - [`seven_times_square_unconditional_gt_7e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18164)：28 条纯内核证书（`cert_r27_7sq_1a1..4`）穷举全部 **10,259 个**候选 $X \le 10^8$（**同时覆盖偶 $X$ 与奇 $X$**！），无条件证明 **$10^8 < X$ 且 $7 \times 10^{16} < n$**，击杀显式 ABC 界 $B \le 7 \times 10^{16}$（$1/3$）、$K \le 641$（$1/4$）、$K \le 2{,}338$（$1/5$）。

### 突破五：Round 27 统一零极小性主定理——将剩余一般 `k = 1` Pell 核推高至 $a_0', b_0' \ge 10,\; a_0' b_0' \ge 110$
- **Lean 定理**：
  - [`exists_squarefree_pell_core`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14324)
  - [`round27_small_core_le7_master`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18343)

对**任意**规范 3-full 相邻见证 $W$（**零 `hmin`**），在排除平方端点 $\{1\}$ 及 Round 26–27 全部小核 $\{2, 3, 5, 6, 7\}$ 后，由于 $4 = 2^2,\; 8 = 2^3,\; 9 = 3^2$ 均非无平方，无平方互素核 $(a_0', b_0')$ 自动跳过 $\{8, 9\}$，无条件强制：
$$
10 \le a_0',\qquad 10 \le b_0',\qquad 110 \le a_0' b_0'
$$
（最小剩余互素无平方核对为 $(10, 11)$，乘积 $110$，较 Round 26 的 $30$ 抬升 **$3.67\times$**！）。

| 小核窗口（零 `hmin`） | 强制定理模数 | 穷举候选数（$X \le 10^8$） | 无条件高度下界 | 击杀显式 ABC 界（$1/4$ / $1/5$） | 代数环 & 全域湮灭素数幂乘子数 |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`5*X² ± 1`**（$a_0'=5 \lor b_0'=5$） | $20 \mid X$ | 7,743 | $n > 5 \times 10^{16}$ | $K_4 \le 606,\; K_5 \le 2{,}186$ | $\mathbb{Z}[\sqrt{-5}]$（$h=2$），9/81 全域模 9 + 6+6 = **12 组** |
| **`6*X² ± 1`**（$a_0'=6 \lor b_0'=6$） | $6 \mid X$ | 14,226 | $n > 6 \times 10^{16}$ | $K_4 \le 625,\; K_5 \le 2{,}267$ | $\mathbb{Z}[\sqrt{-6}]$（$h=2$），6/54 模 9 + 13+10 = **23 组** + $p \ge 19$ |
| **`7*X² ± 1`**（$a_0'=7 \lor b_0'=7$） | $7 \mid X$（$-1$ 侧 $28 \mid X$） | 10,259（偶奇全覆） | $n > 7 \times 10^{16}$ | $K_4 \le 641,\; K_5 \le 2{,}338$ | $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$（$h=1$），8/72 模 9 + 10+12 = **22 组** |
| **剩余一般 `k = 1` 核** | $a_0', b_0' \notin \{1,2,3,5,6,7\}$ | — | — | — | 无条件强制 **$10 \le a_0',\; 10 \le b_0',\; 110 \le a_0' b_0'$** |

---

## 3. 21 条公开主定理完整行号与公理审计索引

全部 21 条定理在 [SmallCoreLe7Obstructions.lean](../../erdos366_bare/SmallCoreLe7Obstructions.lean) 中均已执行 `#print axioms`，依赖严格为 `[propext, Classical.choice, Quot.sound]`：

1. [`exists_squarefree_pell_core`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14324)
2. [`not3FullLe6e16_sound`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14660)
3. [`not3FullLe7e16_sound`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L14728)
4. [`five_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15470)
5. [`six_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15475)
6. [`z5_cube_mod9_all`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15587)
7. [`z6_cube_mod9`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15600)
8. [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L15877)
9. [`five_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16117)
10. [`six_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16152)
11. [`seven_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16465)
12. [`w7_cube_mod9`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16619)
13. [`w7_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L16872)
14. [`seven_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17101)
15. [`five_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17265)
16. [`five_times_square_unconditional_gt_5e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17439)
17. [`six_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17629)
18. [`six_times_square_unconditional_gt_6e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L17799)
19. [`seven_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18010)
20. [`seven_times_square_unconditional_gt_7e16`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18164)
21. [`round27_small_core_le7_master`](../../erdos366_bare/SmallCoreLe7Obstructions.lean#L18343)

---

## 4. 剩余真正数学障碍与后续推进建议

1. **奇 $X$ 在 $7X^2 + 1$ 侧的代数特征**：虽然本轮的纯内核穷举已同时覆盖 $7X^2 + 1$ 的偶 $X$ 与奇 $X$ 直至 $X > 10^8$（$n > 7 \times 10^{16}$），但对奇 $X$（$7X^2 + 1 = 8 \cdot \frac{7X^2 + 1}{8}$），需在 $\mathbb{Z}[\omega_7]$ 中先剥离分裂素理想 $\mathfrak{p}_2^3$（范数 $8$），对应另一族三次方程 $(2a + b)(a^2 + ab - 5b^2) = 1$ / 扭点分析；同时一般非纯立方情形仍含无穷多 $(g, i)$ 系数。
2. **后续最具结构价值的推进路线**：
   - **路线 A（继续推进 `k = 1` 规范 Pell 核的 $D_0 = a_0' b_0'$ 耦合分析与下一批无平方核 $a_0', b_0' \in \{10, 11, 13, 14, 15\}$）**：特别注意 $h(\mathbb{Q}(\sqrt{-10})) = 2$、$h(\mathbb{Q}(\sqrt{-11})) = 1$、$h(\mathbb{Q}(\sqrt{-13})) = 2$、$h(\mathbb{Q}(\sqrt{-14})) = 4$、$h(\mathbb{Q}(\sqrt{-15})) = 2$ 皆满足 $\gcd(h, 3) = 1$，本轮的纯整数无理想同余下降框架可直接向 $d = 10, 11, 13, 15$ 复用。
   - **路线 B（回到 `k = 3` 全四分支统一化与 $k = 5, 7$ 奇指标高幂障碍）**：结合 Round 25（`k = 3` 第四分支）与 Round 26–27（`k = 2` 与 `k = 1` 小核），系统构建 `k = 3` 分支 1–3 与奇指标 $k \ge 5$ 的规范 Pell 核下界与无条件阻碍。
