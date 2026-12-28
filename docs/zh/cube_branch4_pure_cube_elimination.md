# Round 24：Ljunggren (1942)、Ljunggren–Baulin (1960) 与 $k=3$ 第四分支纯立方子分支无条件排除（零极小性、零 Mathlib、Bare Lean 4.33.1 完整形式化）

## 一、核心结论与四层诚实边界

本轮（Round 24）在 **Bare Lean 4.33.1**（仅 `import Lean`，**零 Mathlib、零 `Real` / `Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、零自定义公理**）下，完整形式化并无条件证明了：

1. **Ljunggren (1942) 丢番图方程完整解分类**（[ljunggren_1942_sq_add_add_one_eq_cube](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20496)）：
   $$\forall w, y \in \mathbb{Z},\quad w^2 + w + 1 = y^3 \iff (w, y) \in \{(0, 1),\; (-1, 1),\; (18, 7),\; (-19, 7)\}.$$
2. **Ljunggren–Baulin (1960) 三次 Thue 方程及其 $-1$ 对偶完整解分类**（[ljunggren_baulin_1960_cubic_thue](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20547)、[ljunggren_baulin_1960_cubic_thue_neg](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20631)）：
   $$a^3 - 3ab^2 + b^3 = 1 \iff (a, b) \in \{(1,0),\; (0,1),\; (-1,-1),\; (-3,-2),\; (2,-1),\; (1,3)\},$$
   $$a^3 - 3a^2b + b^3 = -1 \iff (a, b) \in \{(0,-1),\; (-1,0),\; (1,1),\; (2,3),\; (1,-2),\; (-3,-1)\}.$$
3. **Erdős Problem 366（弱变体）$k=3$ 第四分支纯立方子分支的完全无条件排除（零极小性！）**（[cube_branch4_pure_cube_impossible](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20707)）：
   结合 Round 20/23 已无条件证得的 $23 \le w$（[cube_branch4_eisenstein_3full_and_thue](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L8222)），直接推出对**任意高度**（不依赖反例极小性！）的 $k=3$ 第四分支见证：
   $$\forall y \in \mathbb{N},\quad w^2 + w + 1 \neq y^3.$$
4. **无条件强迫非立方素因子、$g_{\max} i_{\max} \ge 7$ 与极大序导体 $7\times$ 提升**（[cube_branch4_forced_noncubic_prime_and_gi_ge7](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20736)、[cube_branch4_round24_master_obstruction](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20884)）：
   - 对任意 $k=3$ 第四分支见证（零极小性！），必存在素数 $p \mid (w^2 + w + 1)$ 满足
     $$p \equiv 1 \pmod{6},\quad p \ge 7,\quad p \nmid (2w+1),\quad v_p(w^2+w+1) \not\equiv 0 \pmod 3,$$
     从而 $v_p(w^2+w+1) \in \{4, 5\} \cup [7, \infty)$；
   - 在大侧（$\sigma = 1$ 时为 $(g, i, A, a', d_a)$；$\sigma = -1$ 时为 $(h, j, B, b', d_b)$），该素数必整除 $g_{\max}$ 或 $i_{\max}$，精确落入两支之一：
     - $p \mid g_{\max}$ 且 $v_p(w^2+w+1) \in \{4\} \cup [7, \infty)$；
     - $p \mid i_{\max}$ 且 $v_p(w^2+w+1) \in \{5\} \cup [8, \infty)$；
   - 由此无条件强迫 $g_{\max} i_{\max} \ge 7$ 且 $A_{\max} = g_{\max} i_{\max}^2 \ge 7$；
   - 只要满足极大序无平方因子条件 $\mathrm{Squarefree}(a_{\max})$ 且（$p \mid g_{\max}$ 或 $v_p(w^2+w+1) \ge 6$），自动触发 Round 23 的 $7\times$ 导体提升：$p \mid d_{\max}$ 且 $49(2w+1) \le d_{\max}^2$；在极小反例上结合 $w \ge 10^9$ 自动将大侧导体推高至 $d_{\max} \ge 313{,}050$、双侧乘积导体推高至
     $$d_a d_b \ge 313{,}050 \times 25{,}820 = 8{,}082{,}951{,}000 > 8.08 \times 10^9.$$

### 四层诚实交付矩阵

| 层级 | 文件 | 验证状态 |
| :--- | :--- | :--- |
| **Layer 1（Bare Lean 4.33.1 独立证明）** | [CubeBranch4PureCubeElimination.lean](../../erdos366_bare/CubeBranch4PureCubeElimination.lean) | **21,030 行**，`LEAN_EXIT=0`，0 错误，0 警告，17 个公开主定理 `#print axioms` 全部严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2（Python + PARI/GP 2.19.1 独立交叉证书）** | [cube_branch4_pure_cube_cert.py](../../certs/cube_branch4_pure_cube_cert.py) | `CERT_EXIT=0`，`PARI_R24_ALL_OK=1`，`ALL_ROUND24_CERTS_PASSED=1` |
| **Layer 3（中文完整证明笔记）** | [cube_branch4_pure_cube_elimination.md](./cube_branch4_pure_cube_elimination.md) | 本文件 |
| **Layer 4（未改动基线与真实开放边界）** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean) | **保持原样未改动**；原始弱变体命题（`sorry`）仍严格开放；$k=3$ 第四分支中非纯立方情形（$w \ge 10^9$ 且 $g_{\max} i_{\max} \ge 7$）仍待后续攻关 |

---

## 二、总体证明路线图（全纯整数、零实数库架构）

为在完全不依赖 Mathlib 实数分析与代数数论库的前提下于 Bare Lean 4.33.1 中完成 Ljunggren (1942) 的全流程机器验证，本轮将整个证明分解为六个完全自洽的纯整数模块：

1. **Section 1（`Round24Z6`）：纯三次整数环 $\mathbb{Z}[\alpha]$（$\alpha = \sqrt[3]{6}$）的主理想整环（PID）与基本单位群分类。**
   - 用 $3\times 3$ Hermite 正规型（`Z6HNF`）刻画一切非零理想，构造 11 个小素数（$p \le 31$）的完整素理想分解表与一维抽屉原理 Minkowski 界（$< 37 \cdot \mathrm{index}$），证明所有理想主化（[z6hnf_is_principal](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L15208)）与 Bézout 等式（[z6_bezout](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L15344)）。
   - 用纯整数二次型下界与 88 点有限盒检验，证明单位群 $\mathbb{Z}[\alpha]^\times = \{\pm \varepsilon^k\}$（其中 $\varepsilon = 1 - 6\alpha + 3\alpha^2$，$\varepsilon^{-1} = 109 + 60\alpha + 33\alpha^2$，$N(\varepsilon) = 1$）（[z6_unit_classification](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L16266)）。
   - 将 $w^2 + w + 1 = y^3$ 化为 $(2w+1)^2 + 3 = 4y^3 \iff 8y^3 - 6 = 2X^2$，在 $\mathbb{Z}[\alpha]$ 中利用 $2 = \pi_2^3 \varepsilon^{-1}$（$\pi_2 = 2 - \alpha$）与互素平方分解，无损归约为两个精确分支（[z6_sq_add_three_four_cube_factor](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L16303)）：
     $$2y - \alpha = \pi_2 \beta^2 \quad (e=0) \qquad \text{或} \qquad 2y - \alpha = \pi_2 \varepsilon^{-1} \beta^2 \quad (e=1).$$

2. **Section 2（`Round24Z6`）：分支 $e = 1$ 的初等圆锥曲线闭式解（唯一解 $y = 7$）。**
   - 设 $\beta = u + v\alpha + t\alpha^2$，提取 $\pi_2 \varepsilon^{-1} = 20 + 11\alpha + 6\alpha^2$ 乘积的 $\alpha^2$ 系数得零圆锥曲线 $L_1 L_3 = L_2^2$，其中
     $$L_1 = u + 2v + 4t,\quad L_2 = -8u - 16v - 33t,\quad L_3 = 61u + 123v + 264t.$$
   - 由整数参数化 $L_1 = ks^2,\; L_2 = ksr',\; L_3 = kr'^2$ 及精确线性反演代回 $\alpha$ 系数 $-1$，得出四次因子恒等式：
     $$k^2 s \big(4(r' + 9s)^3 - 3s^3\big) = 1.$$
   - 立即强迫 $k^2 = 1$、$s = \pm 1$ 及 $(r' + 9s)^3 = s^3$，唯一解出 $u = -5k,\; v = 3k,\; t = 0$，从而 $2y = 14k^2 \implies y = 7$（[z6_branch_e1_unique_solution](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L16537)）。

3. **Section 3A（`Round24Z6`）：分支 $e = 0$ 到首一四次 Thue 方程的精确归约。**
   - 对比 $2y - \alpha = (2 - \alpha)\beta^2$ 的 $\alpha^2$ 系数给出 $(v - 2t)(u - v - 2t) = t^2$；参数化后代回 $\alpha$ 系数 $-1$，消去 $k^2 = 1$ 得到首一四次 Thue 方程（[z6_branch_e0_to_quartic_thue](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L16626)）：
     $$s^4 - 6s^2 z^2 - 4s z^3 - 3 z^4 = 1,$$
     并且只要 $z = 0 \land s = \pm 1$ 即推得 $y = 1$。

4. **Section 3B（`Round24ZEta`）：四次单生环 $\mathbb{Z}[\eta]$（$\eta^4 - 6\eta^2 - 2\eta + 6 = 0$）的纯整数单位群分类。**
   - 构造正规表示矩阵 `zeMat` 并由多重线性交错行列式证明 $\det(AB) = \det(A)\det(B)$（[det4_mul](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L16958)），验证精确嵌入范数恒等式：
     $$N_{\mathbb{Z}[\eta]/\mathbb{Z}}\big((s + 3z) - z\eta^2\big) = s^4 - 6s^2 z^2 - 4s z^3 - 3 z^4.$$
   - 记两个基本单位 $u_1 = 5 - 3\eta - 2\eta^2 + \eta^3$（$N(u_1)=1$）与 $u_2 = -1 + \eta$（$N(u_2)=-1$）。
   - **纯整数 $T_2$ 极小化证明 $\mathbb{Z}[\eta]^\times = \{\pm u_1^i u_2^j\}$（完全不引入 `Real`！）：**
     1. 构造整数 Gram 二次型 `zeQ0`（对应 $10^4 \cdot T_2(w)$ 的整数取整）并用 5 组精确 4 平方 $LDL^T$ SOS 恒等式证明全局正定性 `zeQ0 w ≥ 2800*(a^2+b^2+c^2+d^2)` 及有限盒界 `zeQ0 w ≤ 225000 ⇒ |a|≤6, |b|≤4, |c|≤3, |d|≤1`。
     2. 在该 2,535 点有限盒上通过内核 `by decide` 精确枚举全部范数 $\pm 1$ 单位，验证全为 $\pm u_1^i u_2^j$。
     3. 对任意局部极小单位 $w$（即乘以 $u_1, u_1^{-1}, u_2, u_2^{-1}, u_1 u_2$ 均不减小 `zeQ0`），从基分母 $D_0 = 2^{28} = 268{,}435{,}456$（实根初盒 $p_{1,0} = 241{,}485{,}987$，$p_{2,0} = 646{,}226{,}796$）做任意深度 $k$ 二分直到 $D = D_0 \cdot 2^k \ge 10^{16} M^4$。
     4. 利用 $D_0 = 2^{28}$ 盒上全部 10 个对称 Gram 项的顶层 `by decide` 证书，证明一致三明治界 $349 D^6 Q_0(w) \le 3{,}500{,}000\, S(w) \le 351 D^6 Q_0(w)$；再利用 4 阶矩阵相似分解与精确微扰界证明 $1000\, X Y Z^2 \le 1001\, D^{24}$ 与 5 条保守线性不等式。
     5. 用 4 情形纯整数 Bernstein 多项式正性证书（$B = 22,\; B^4 = 234{,}256$）推出 $(X + Y + 2Z)^4 \le 234{,}256\, X Y Z^2$，从而强制 $Q_0(w) \le 225{,}000$！
     6. 对 `(zeQ0 w).toNat` 做强归纳，完成全部单位分类（[ze_unit_classification](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L19805)）及范数 $+1$ 单位分类 $w = \pm v_1^m v_2^n$（$v_1 = u_1,\; v_2 = u_2^2$）（[ze_norm_one_unit_classification](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L19869)）。

5. **Section 4（`Round24ZEta`）：模 $8$ + 模 $7$ 陪集筛与纯整数 $7$-进 Skolem 提升。**
   - 由 $w = (s+3z) - z\eta^2 = \pm v_1^m v_2^n$ 得 $\eta$ 系数与 $\eta^3$ 系数同时为零（$w_b = w_d = 0$）。
   - **模 $8$ 筛**（$v_1^{16} \equiv 1,\; v_2^8 \equiv 1 \pmod 8$，128 陪集 `by decide`）：唯一存活陪集满足 $4 \mid m,\; 2 \mid n,\; 8 \mid (m + 2n)$。
   - **模 $7$ 筛**（$v_1^{24} \equiv 1,\; v_2^8 \equiv 1 \pmod 7$，192 陪集 `by decide`）：叠加模 $8$ 同余条件后仅余 $(0, 0)$，强迫 **$24 \mid m$ 且 $8 \mid n$**！
   - **纯整数 $7$-进 Skolem 提升**（零 $p$-进数库！）：
     令 $m = 24M,\; n = 8N$。直接核验
     $$v_1^{24} \equiv 1 + 7 A_1 \pmod{49},\quad v_2^8 \equiv 1 + 7 A_2 \pmod{49},$$
     其中 $A_1 = (5, 3, 5, 3)$、$A_2 = (4, 2, 5, 6)$。若 $(M, N) \neq (0, 0)$，提取最大公共 $7$-幂次 $M = 7^j M_0,\; N = 7^j N_0$（$7 \nmid \gcd(M_0, N_0)$）。利用二阶截断二项式归纳（模 $7^{j+3}$ 下 $p^3$ 与 $7p^2$ 均被整除）证得
     $$v_1^{24M} v_2^{8N} \equiv 1 + 7^{j+1}(M_0 A_1 + N_0 A_2) \pmod{7^{j+2}}.$$
     提取 $b, d$ 分量归零条件得 $7 \mid (3M_0 + 2N_0)$ 且 $7 \mid (3M_0 + 6N_0)$；行列式 $3\cdot 6 - 3\cdot 2 = 12 \equiv 5 \not\equiv 0 \pmod 7$ 立即给出 $7 \mid M_0$ 且 $7 \mid N_0$，矛盾！从而 $m = n = 0$（[ze_bd_zero_implies_zero_exp](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20394)），故四次 Thue 方程仅有平凡解 $s = \pm 1,\; z = 0$（[ze_quartic_thue_solution](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20453)）。

6. **Section 5–6：Ljunggren (1942)、Ljunggren–Baulin (1960) 与 $k=3$ 第四分支无条件纯立方排除。**
   - 合并 Section 1–4 得 Ljunggren (1942)（[ljunggren_1942_sq_add_add_one_eq_cube](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20496)）。
   - 对三次 Thue 方程 $F = a^3 - 3ab^2 + b^3 = 1$，令 $P = ab(a-b),\; w = -3P,\; y = a^2 - ab + b^2$，由精确多项式恒等式
     $$y^3 = F^2 - 3PF + 9P^2 = w^2 + w + 1$$
     直接套用 Ljunggren (1942)；$3 \mid w$ 立即淘汰 $w = -1, -19$，仅余 $w = 0$（得 $(1,0),(0,1),(-1,-1)$）与 $w = 18, y = 7$（$(2a-b)^2 + 3b^2 = 28 \implies a \in [-4,4], b \in [-3,3]$，63 点 `by decide` 得 $(-3,-2),(2,-1),(1,3)$）（[ljunggren_baulin_1960_cubic_thue](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20547)）。经 $(a,b) \mapsto (-b,-a)$ 即得 $-1$ 对偶（[ljunggren_baulin_1960_cubic_thue_neg](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20631)）。
   - 接入 Round 23 的 $k = 3$ 第四分支主发动机，无条件（零极小性！）证得 $w^2 + w + 1 \neq y^3$（[cube_branch4_pure_cube_impossible](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20707)）、强迫非立方素因子与 $7 \le g_{\max} i_{\max} \le A_{\max}$（[cube_branch4_forced_noncubic_prime_and_gi_ge7](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20736)），以及 Round 24 总综合障碍定理（[cube_branch4_round24_master_obstruction](../../erdos366_bare/CubeBranch4PureCubeElimination.lean#L20884)）。

---

## 三、Bare Lean 4.33.1 与独立证书复验记录

- **Lean 编译器**：`lean`
- **命令**：`& 'lean' '.\CubeBranch4PureCubeElimination.lean'`
- **结果**：`LEAN_EXIT=0`（21,030 行，0 错误，0 警告，用时 3m36s）。
- **词元审计**：去除注释后，代码中 `sorry`、`axiom `、`native_decide`、`nlinarith`、`Real.sqrt`、`set_option`、`Mathlib` 全部为 **0 命中**。
- **公理审计**：全部 17 个 Round 24 公开主定理 `#print axioms` 输出均为严格标准公理 `[propext, Classical.choice, Quot.sound]`。
- **独立 Python + PARI/GP 2.19.1 证书**：`python .\cube_branch4_pure_cube_cert.py` 输出 `PARI_R24_ALL_OK=1`、`ALL_ROUND24_CERTS_PASSED=1`、`CERT_EXIT=0`。

---

## 四、后续研究方向（非纯立方子分支）

本轮已经**完全关闭** $k=3$ 第四分支中最顽固的纯立方子分支（$w^2 + w + 1 = y^3$，即 $g_{\max}$ 与 $i_{\max}$ 均不与 $w^2+w+1$ 共享素因子的情形）。现在 $k=3$ 第四分支的任何可能解都必须同时满足：

1. $w \ge 10^9$（极小反例）且 $\max(n_1, n_2) > 1.6 \times 10^{55}$；
2. 必含非立方艾森斯坦素因子 $p \mid (w^2 + w + 1)$（$p \equiv 1 \pmod 6,\; p \ge 7$），且 $p \mid g_{\max} \lor p \mid i_{\max}$，从而 $A_{\max} = g_{\max} i_{\max}^2 \ge 7$；
3. 若 $\mathrm{Squarefree}(a_{\max})$ 且（$p \mid g_{\max}$ 或 $v_p \ge 6$），自动拥有 $d_{\max} \ge 313{,}050$ 与 $d_a d_b > 8.08 \times 10^9$。

下一步的自然主攻方向是：利用 $k=3$ 第四分支已经强迫出现的非平凡带系数艾森斯坦三次 Thue 方程
$$\mu \gamma^3 \equiv w - \omega \quad \big(N(\mu) = g_0 i_0^2 \ge 7\big),$$
结合已验证的小侧 $\mathbb{Z}[\sqrt{-2}]$ 下降与极大序导体传递，进一步压缩 $g_{\max}, i_{\max}$ 与 $a_{\max}, b_{\max}$ 的兼容窗，或转向第二优先级的 Euler 1738 型平方端点分支。
