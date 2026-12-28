# Erdős Problem 366（弱变体）Round 23：`k = 3` 第四分支深度 Eisenstein 与 $\mathbb{Z}[\sqrt{-2}]$ 下降、双侧精确导体素因子传递与纯内核 $w \ge 10^9$ 认证

## 1. 四层严格诚实边界声明

本轮研究严格遵守四层诚实边界：

- **Layer 1（Bare Lean 4.33.1 机械核验证）：** 全部 21 条 Round 23 新增公理级主定理均在独立纯内核文件 [CubeBranch4EisensteinDescent.lean](../../erdos366_bare/CubeBranch4EisensteinDescent.lean)（共 12,983 行，`import Lean` 唯一依赖，**零 Mathlib、零 `Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option maxRecDepth/maxHeartbeats`、零 `sorry`、零自定义公理**）中由 Lean 4.33.1 内核独立验证通过，全部 21 条主定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。
- **Layer 2（独立 PARI/GP 2.19.1 + Python 精确证书）：** [cube_branch4_eisenstein_cert.py](../../certs/cube_branch4_eisenstein_cert.py) 独立核验了 $w \le 10^{12}$ 范围内满足 $24 \mid w(w+1)$、$v_3(w(w+1)) \in \{1,2\}$ 且 $(w, w+1)$ 除 3 外 3-full 的所有参数（唯一解为 $w = 8$，且 $8^2+8+1=73$ 非 3-full），核验了双侧 3-adic 精确因子律、纯立方 $w^2+w+1=y^3$ 模 72 同余刚性、2-adic Ramanujan–Nagell 提升律及 $w \ge 10^9$ 下全部精确数值阈值。
- **Layer 3（完整自包含数学证明笔记）：** 即本文档。
- **Layer 4（未解决边界声明）：**
  1. 原始开放目标 [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean) 保持完全未修改（9 行，含 `sorry`），**弱变体一般情形尚未关闭**。
  2. Round 21 基线 [EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean) 与 Round 22 无条件有限性基线 [Erdos366Unconditional.lean](../../abc_conjectures/Erdos366Unconditional.lean) 均保持原样未动。
  3. **`k = 3` 第四分支本身亦尚未完全关闭：** 本轮已完全消除全部 $w < 10^9$ 的极小反例、完全排除 $4V'+3 = 3^k$ / $y^2$ / $y^3$ / $y^m$ ($m \equiv 5,7 \pmod 8$) / $y^{11}, y^{17}, y^{19}$、并强制推出双侧互素导体素因子与 $d_{\max}d_{\min} \ge 1.15 \times 10^9$、$\max(n_1,n_2) > 1.6 \times 10^{55}$；残余缺口明确界定为两类高高度情形：（i）纯立方情形 $w^2+w+1=y^3$ 归约至三次 Thue 方程 $a^3-3a^2b+b^3=-1$（或 $a^3-3ab^2+b^3=1$）联合三元组 $(A, B, 3D)$ 均为 3-full 的 ABC 方程（Ljunggren 1942 / Skolem $p$-adic 方法尚未在纯内核中形式化）；（ii）非纯立方情形 $w \ge 10^9$ 同时满足 $w^2+w+1$ 为 3-full、$4w^2+4w+3$ 除 3 外 2-full 及 $(w, w+1)$ 除 3 外 3-full 且 $v_3(w(w+1)) \in \{1,2\}$。

---

## 2. 问题背景与 `k = 3` 第四分支的代数结构

在二次域佩尔单位幂指数 $k = 3$ 的第四分支中，Chebyshev 参数满足：
$$24 \mid V',\qquad V' = w(w+1),\qquad V'+1 = w^2+w+1,$$
$$P_1(V') = 4V'+1 = (2w+1)^2,\qquad Q_1(V') = 4V'+3 = (2w+1)^2 + 2.$$
极大侧与极小侧规范 3-full 整数分别为：
$$n_{\max} = (w^2+w+1)(2w+1)^4 = a_{\max}^3 g_{\max}^4 i_{\max}^5,\qquad n_{\min} = w(w+1)(4w^2+4w+3)^2 = a_{\min}^3 h_{\min}^4 j_{\min}^5,$$
其中导体 $(d_{\max}, d_{\min})$ 与无平方因子核 $(a_{\max}', b_{\min}')$ 满足：
$$a_{\max}' d_{\max}^2 = g_{\max} u_{\max},\quad w^2+w+1 = a_{\max}' m_{\max}^2,\qquad b_{\min}' d_{\min}^2 = h_{\min} v_{\min},\quad w(w+1) = b_{\min}' l_{\min}^2.$$

Round 20（[EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean#L8223-L8676)）仅利用了极大侧 $w^2+w+1 \in \mathbb{Z}[\omega]$ 与 $2w+1 \le d_{\max}^2$，在极小反例下仅推出 $w \ge 3000$、$d_{\max} \ge 78$、$\max(n_1,n_2) > 1.16 \times 10^{22}$，而对极小侧因子 $Q_1 = (2w+1)^2 + 2$ 与双侧导体联动完全未加利用。

Round 23 通过引入**纯整数欧几里得环 $\mathbb{Z}[\sqrt{-2}]$ 完整算术理论**、**初等 2-adic Ramanujan–Nagell 定理**、**双侧精确 $p$-adic 导体素因子传递律**、**纯立方 $w^2+w+1=y^3$ 刚性消去**以及**分段 3-full 参数化立方根纯内核筛法**，实现了从单侧 $w \ge 3000$ 到双侧 $w \ge 10^9$ 的数量级跃迁。

---

## 3. 六大支柱核心数学证明

### 支柱一：纯整数欧几里得环 $\mathbb{Z}[\sqrt{-2}]$ 与零二次互反素因子律（Theorems 1A–1F）

定义纯整数结构 `Z2Int` 表示 $a + b\sqrt{-2} \in \mathbb{Z}[\sqrt{-2}]$，范数 $N(a+b\sqrt{-2}) = a^2 + 2b^2 \ge 0$。

1. **带余除法（`z2_div_mod`）：** 对任意 $\alpha, \beta \in \mathbb{Z}[\sqrt{-2}]$（$\beta \ne 0$），设 $D = N(\beta) > 0$，$p = \alpha\bar{\beta}$，取最近整数商 $q_i = \lfloor (2p_i + D)/(2D) \rfloor$，则余数 $r = \alpha - \beta q$ 满足 $|2(p_i - Dq_i)| \le D$，从而恒等式
   $$3D^2 - 4(u^2 + 2v^2) = (D-2u)(D+2u) + 2(D-2v)(D+2v) \ge 0$$
   直接给出 $N(r) \le \frac{3}{4} D < N(\beta)$。
2. **Bézout 与二单位定理（`z2_bezout`, `z2_unit_iff`）：** 沿范数强归纳得 Bézout 恒等式；由 $a^2 + 2b^2 = 1 \iff (a,b) \in \{(\pm 1, 0)\}$，单位群仅为 $\{\pm 1\}$。因此**任意奇数次幂提取完全无单位因子**（`z2_coprime_pow_up_to_unit`）：若 $\gcd(\alpha, \bar{\alpha}) = 1$ 且 $N(\alpha) = y^m$（$m$ 奇），则精确存在 $\gamma \in \mathbb{Z}[\sqrt{-2}]$ 使 $\alpha = \gamma^m$（将 $-1 = (-1)^m$ 吸收进 $\gamma$）。
3. **零二次互反素因子律（`prime_dvd_sq_add_two_mod_eight`）：** 对任意奇素数 $p \mid X^2 + 2$（**不要求 $X$ 为奇数**），对 $p$ 与 $X+\sqrt{-2}$ 作 Bézout 得 $d$，$N(d) \mid p^2$。若 $N(d) = 1$ 或 $p^2$ 均推出 $p \mid 1$ 矛盾，故必有 $p = N(d) = a^2 + 2b^2$。由于 $p$ 奇，必 $a$ 奇，从而 $a^2 \equiv 1 \pmod 8$ 且 $2b^2 \equiv 0, 2 \pmod 8$，立得
   $$p \equiv 1 \text{ 或 } 3 \pmod 8.$$
4. **第四分支极小侧 2-full 与素因子下界（`branch4_Q1_2full_away3_and_mod8_primes`，零极小性）：** 因为 $n_{\min} = V'(4V'+3)^2$ 是 3-full 且 $\gcd(V', 4V'+3) \mid 3$，对每个素因子 $p \mid 4V'+3$（$p \ne 3$）必有 $p \nmid V'$，于是 $3 \le v_p(n_{\min}) = 2v_p(4V'+3) \implies v_p(4V'+3) \ge 2$，即 $p^2 \mid 4V'+3$；结合 $p \equiv 1,3 \pmod 8$ 且 $p \ne 3$（排除 $2,3,5,7,9$），必然有 **$p \ge 11$**。

### 支柱二：Fermat–Euler 1770、初等 Gauss 引理、模 8 普适排除与 2-adic Ramanujan–Nagell（Theorems 2A–2E）

1. **Fermat–Euler 1770（`fermat_euler_1770_sq_add_two_eq_cube`）：** 若 $X^2 + 2 = y^3$，模 8 排偶知 $X$ 必奇，故 $X+\sqrt{-2} = (a+b\sqrt{-2})^3$，虚部 $1 = b(3a^2-2b^2) \implies b = \pm 1$；$b=-1$ 得 $3a^2=1$ 矛盾；$b=1$ 得 $a^2=1$，由 $X = a^3 - 6a \ge 0$ 唯一解得 $(X,y) = (5,3)$。
2. **初等纯整数 Gauss 引理（`gauss_lemma_neg_two`）：** 对任意奇素数 $p = 2h+1$，令 $q = \lfloor h/2 \rfloor = \lfloor p/4 \rfloor$，$r = h - q \in \{q, q+1\}$，将乘积 $\prod_{j=1}^q (2j) \cdot \prod_{j=1}^r (p - 2(q+j))$ 精确重排为偶数与奇数交错乘积 $h!$，同时模 $p$ 同余于 $(-1)^r 2^h h!$。消去 $h!$ 并乘以 $(-1)^q$ 即得
   $$p \mid (-2)^{(p-1)/2} - (-1)^{\lfloor p/4 \rfloor}.$$
3. **普适模 8 与小指数排除（`sq_add_two_ne_prime_pow_mod8_and_small`）：**
   - 对任意奇数 $m \ge 3$，若 $X^2+2=y^m$，由 $X+\sqrt{-2} = (a+b\sqrt{-2})^m$ 得 $b=\pm 1$ 且 $a$ 奇；在模 4 下 $\alpha^2 \equiv -1 + 2\sqrt{-2}$，$\alpha^4 \equiv 1$，无论 $m \equiv 1$ 或 $3 \pmod 4$ 均有 $\operatorname{Im}(\alpha^m) \equiv b \pmod 4$，故必 **$b = +1$**。
   - 进一步在模 8 下，对奇 $a$ 有 $a^2 \equiv 1 \pmod 8$，从而 $(a+\sqrt{-2})^4 \equiv 1 + 4\sqrt{-2} \pmod 8$、$(a+\sqrt{-2})^8 \equiv 1 \pmod 8$。因此对**一切正整数 $m \equiv 5$ 或 $7 \pmod 8$（不限素数！）**，均有 $\operatorname{Im}((a+\sqrt{-2})^m) \equiv 5 \not\equiv 1 \pmod 8$，彻底排除 $X^2+2 = y^m$！
   - 对 $m = 11, 17, 19$，分别在模 $5, 13, 11$ 下核验全部剩余类 $\operatorname{Im}((r+\sqrt{-2})^m) \not\equiv 1$，完全排除；偶次幂 $X^2+2=Y^2$ 直接排除。
4. **完全初等 2-adic Ramanujan–Nagell 定理（`ramanujan_nagell_sq_add_two_eq_three_pow`）：** 完整证明
   $$X^2 + 2 = 3^k \iff (X,k) \in \{(1,1), (5,3)\}.$$
   - 对 $k \le 4$ 与偶 $k$ 直接验证/排除；对奇 $k \ge 5$，由唯一分解得 $X+\sqrt{-2} = \gamma^k$，$N(\gamma) = 3 \implies \gamma \in \{\pm 1 \pm \sqrt{-2}\}$，故 $\operatorname{Im}((1+\sqrt{-2})^k) = \pm 1$。
   - **2-adic 精确提升引理：** 归纳证明对所有 $m \ge 2$，
     $$(1+\sqrt{-2})^{2^m} = (1 + 2^{m+1} A) + 2^m(2B+1)\sqrt{-2},$$
     且任意奇数次幂 $(2s+1)$ 保持该 2-adic 形式不变。
   - 若 $k \equiv 1 \pmod 4$，写 $k-1 = 2^m(2s+1)$（$m \ge 2$），乘以 $1+\sqrt{-2}$ 得虚部 $1 + 2^m(2C+1) \notin \{\pm 1\}$（$=1$ 迫使 $2C+1=0$ 矛盾；$=-1$ 模 4 矛盾）。若 $k \equiv 3 \pmod 4$（$k \ge 7$），写 $k-3 = 2^m(2s+1)$（$m \ge 2$），乘以 $(1+\sqrt{-2})^3 = -5 + \sqrt{-2}$ 得虚部同样为 $1 + 2^m(\text{奇数}) \notin \{\pm 1\}$，彻底矛盾！
5. **无条件强制极小侧素因子 $p \ge 11$（`branch4_Q1_not_power_and_forced_prime_ge11`，零极小性）：** 因为 $w \ge 23 \implies 2w+1 \ge 47 > 5$，故 $4V'+3 = (2w+1)^2+2 \ne 3^k$，从而必存在素因子 $p \ne 3$ 整除 $4V'+3$，且自动满足 $p \equiv 1,3 \pmod 8$、$p \ge 11$、$p^2 \mid 4V'+3$！

### 支柱三：双侧精确 $p$-adic 导体素因子传递与零极小性联合界（Theorems 3A–3C）

1. **极大侧精确传递与 7× 极大序导体增强（`branch4_max_side_exact_padic_and_new_prime_transfer`）：**
   - 对所有 $p \mid 2w+1$，由于 $\gcd(w^2+w+1, 2w+1) = 1$，精确成立
     $$v_p(g_1) + 2v_p(2w+1) = 3v_p(d_{\max}) + v_p(i_1),$$
     从而 **`rad(2w+1) ∣ d_max`**。
   - **极大序新素因子传递：** 当 $a_{\max}'$ 无平方因子时，若存在素因子 $p \mid w^2+w+1$ 满足 $v_p(w^2+w+1) \in \{4\} \cup [6, \infty)$，则由 $v_p(a_{\max}') + 2v_p(d_{\max}) = v_p(a_{\max}) + 2v_p(g_{\max}) + v_p(i_{\max}) \ge 2$ 与 $v_p(a_{\max}') \le 1$ 必推出 $p \mid d_{\max}$ 且 $p \nmid 2w+1$、$p \equiv 1 \pmod 6$（$p \ge 7$）。对所有素数 $q$ 逐点核验 $v_q(p^4(2w+1)^2) \le 4v_q(d_{\max})$，推出 $p^4(2w+1)^2 \mid d_{\max}^4$，即
     $$49(2w+1) \le p^2(2w+1) \le d_{\max}^2 \iff d_{\max} \ge 7\sqrt{2w+1}\quad\text{（精确 7 倍导体增益！）}.$$
2. **极小侧精确 3-adic 律与零极小性 $d_{\min} \ge 11$（`branch4_min_side_exact_3adic_and_conductor_bounds`）：**
   - 对 $p = 3$ 分类：
     - 若 $9 \mid V'$ 或 $9 \nmid 4V'+3$，则 $v_3(4V'+3) \le 1$，直接由 $v_3(h_1) \le v_3(d_{\min})$ 得 $v_3(h_1) + v_3(4V'+3) \le 3v_3(d_{\min}) + v_3(j_1) + 1$。
     - 若 $v_3(V') = 1$，则 $v_3(b_{\min}') = 1$ 且精确成立 $v_3(4V'+3) = 3v_3(d_{\min}) + 1 - v_3(h_{\min}) + v_3(j_{\min})$，故始终有 $v_3(h_1) + v_3(4V'+3) \le 3v_3(d_{\min}) + v_3(j_1) + 2$。
   - 结合对所有 $p \ne 3$ 的精确等式 $v_p(h_1) + v_p(4V'+3) = 3v_p(d_{\min}) + v_p(j_1)$，证得整除律：
     $$h_1(4V'+3) \mid 9 j_1 d_{\min}^3\quad\text{（当 } 9 \mid V' \text{ 或 } 9 \nmid 4V'+3 \text{ 时加强为 } 3 j_1 d_{\min}^3\text{）}.$$
   - 由此立得：
     - 支柱二强制给出的素数 $p \ge 11$（$p \mid 4V'+3, p \ne 3$）必整除 $d_{\min}$，故**零极小性下 $11 \le d_{\min}$**！
     - $4V'+3 \le 9 d_{\min}^4$ 且 $4h_1^4 v_{\min}^3 < 729 d_{\min}^{10}$（在 $9 \mid V'$ 或 $9 \nmid 4V'+3$ 时加强为 $4V'+3 \le 3 d_{\min}^4$ 且 $4h_1^4 v_{\min}^3 < 27 d_{\min}^{10}$）。
3. **双侧联合导体界与互素双素因子见证（`branch4_joint_two_sided_conductor_bounds`，零极小性）：**
   $$(2w+1)^2(4w^2+4w+3) \le 9(d_a d_b)^4\quad\text{（}9 \mid V'\text{ 时为 } 3(d_a d_b)^4\text{）},$$
   存在不同素数 $p_1 \ge 5$（$p_1 \mid 2w+1$）与 $p_2 \ge 11$（$p_2 \equiv 1,3 \pmod 8, p_2 \mid 4V'+3$）满足 $p_1 p_2 \mid d_a d_b$，且无条件成立 $d_{\max} \ge 7, d_{\min} \ge 11, d_a d_b \ge 77$。

### 支柱四：纯立方 $w^2+w+1=y^3$ 完整 Eisenstein 刚性与极小 3-full ABC 三元组（Theorems 4A–4C）

假设在第四分支中 $w^2 + w + 1 = y^3$：

1. **单位排除、三次 Thue 与模 72 刚性（`branch4_pure_cube_eisenstein_thue_and_72_dvd`）：**
   在 $\mathbb{Z}[\omega]$ 中写出 $w - \omega = u_0 (a + b\omega)^3$（$u_0 \in \{1, \omega, \omega^2\}$，$a^2 - ab + b^2 = y$）。
   - $u_0 = 1$ 迫使 $-1 = 3ab(a-b)$，模 3 矛盾！
   - $u_0 = \omega$ 迫使 $w = -3ab(a-b)$ 且 $a^3 - 3a^2b + b^3 = -1$；模 3 推出 $3 \mid ab(a-b) \implies 9 \mid w$，且 $2 \mid ab(a-b)$ 联合 $8 \mid w(w+1)$ 推出 $8 \mid w$，故 **$72 \mid w$**。
   - $u_0 = \omega^2$ 迫使 $w+1 = 3ab(a-b)$ 且 $a^3 - 3ab^2 + b^3 = 1$，同理 **$72 \mid w+1$**。
   - 两种情形均自动推出 $9 \mid w(w+1)$ 与 $v_3(4V'+3) = 1$（将极小侧 3-adic 因子由 9 自动降为 3！），并通过内核有限证书 `cert_no_small_cubic_thue`（覆盖 $|a|,|b| \le 10$，排除唯一正小解 $w=18$）推出 $\max(|a|,|b|) \ge 11$。
2. **精确导体消去与完全分裂（`branch4_pure_cube_exact_conductor_annihilation`）：**
   对所有 $p \mid y$，由 $3v_p(y) = 3v_p(a_{\max}) + 4v_p(g_{\max}) + 5v_p(i_{\max})$ 模 3 唯一迫使 $v_p(g_{\max}) = v_p(i_{\max}) = 0$，即 $\gcd(g_{\max}, w^2+w+1) = \gcd(i_{\max}, w^2+w+1) = 1$。令 $d_y = \gcd(d_{\max}, y), d_P = d_{\max}/d_y$，逐素数证得四个精确等式：
   $$d_{\max} = d_y d_P\ (\gcd(d_y, d_P) = 1),\qquad a_{\max}' d_y^2 = y,\qquad m_{\max} = y d_y,\qquad g_1 (2w+1)^2 = i_1 d_P^3.$$
3. **极小反例下的 3-full ABC 三元组（`branch4_pure_cube_minimal_threefull_abc_triple`）：**
   在极小反例上结合 $v_3(w(w+1)) \in \{1,2\}$ 与 $9 \mid w(w+1)$，精确锁死 **$v_3(w(w+1)) = 2$**！进而 $|a|, |b|, |a-b|$ 两两互素、满足 $A+B=C$（或其置换）、乘积 $3ABC \in \{w, w+1\}$，且其中两项为与 3 互素的 `ThreeFull` 整数，第三项形如 $3D$（$D$ 为与 3 互素的 `ThreeFull` 整数），三者之一被 8 整除！

### 支柱五：纯内核 $w \ge 10^9$ 认证、$1.6 \times 10^{55}$ 高度爆炸与显式 ABC 封杀（Theorems 5A–5C）

1. **三段素数表 + 参数化立方根 3-full 纯内核筛法（`branch4_minimal_w_ge_1e9`）：**
   对极小反例 $w < 10^9$，由 $v_3(w(w+1)) \in \{1,2\}$ 且 $(w, w+1)$ 除 3 外 3-full，被 3 整除的一侧必写为 $3B$ 或 $9B$，其中 $B \le 333{,}333{,}333$ 是与 3 互素的 3-full 数（写为规范分解 $B = a^3 g^4 i^5$，只需枚举 $i \le 50, g \le 256, a \le 1024$），且 $8 \mid w(w+1)$ 将 $B \bmod 8$ 缩至每种情形仅 2 个剩余类。
   - **纯内核验证架构（零 `native_decide`、零 `set_option`）：** 将 $1009$ 以下全部 169 个素数（$1009^3 > 10^9+1$）切分为 3 段（$57+57+55$）以严格低于默认递归深度 512，利用二进制分裂证书 `cert_covers_part1..3` 机证素数表完备性，叠加小素数二次筛 `badQuadW`（检查 $u = w^2+w+1$ 在 $\{7,13,19,31,37,43\}$ 的立方性与 $q = 4w(w+1)+3$ 在 $\{11,17,19,41,43\}$ 的平方性），由 4 条纯 `by decide` 证书 `cert_r23_c1..c4` 一次性全覆盖 $B \le 333{,}333{,}333$，机证 **`1000000000 ≤ w`**！
2. **十亿级双侧导体爆炸与 $1.6 \times 10^{55}$ 高度下界（`branch4_minimal_billion_explosion`）：**
   - 极大侧导体：$d_{\max} \ge 44{,}722$（7× 极大序增益下 **$d_{\max} \ge 313{,}050$**）；
   - 极小侧导体：$d_{\min} \ge 25{,}820$（$9 \mid V'$ 含全部纯立方情形下 **$d_{\min} \ge 33{,}981$**）；
   - 双侧导体乘积：$d_a d_b \ge 1{,}154{,}722{,}040$（$9 \mid V'$ 下 **$d_a d_b \ge 1{,}519{,}698{,}282$**）；
   - 高度爆炸：$\max(n_1, n_2) = (w^2+w+1)(2w+1)^4 > (10^9)^2(2 \cdot 10^9)^4 = 16 \times 10^{54} = 1.6 \times 10^{55}$！
3. **显式 ABC 乘子封杀（`branch4_minimal_explicit_abc_kills_billion`）：**
   联合 Round 21 精确定理 `erdos366_weaker_explicit_multiplier_bounds`，在极小反例上直接导出：
   - 任何有效界 `LogRadicalBoundInt 1 3 B`（$B \le 1.6 \times 10^{55}$）均导致矛盾；
   - 任何显式 ABC 界 `ExplicitABCBoundInt 1 4 K`（$c \le K \operatorname{rad}(abc)^{5/4}$）当 $K \le 1{,}587{,}401{,}051$ 时完全封杀第四分支；
   - 任何显式 ABC 界 `ExplicitABCBoundInt 1 5 K`（$c \le K \operatorname{rad}(abc)^{6/5}$）当 $K \le 109{,}856{,}054{,}330$ 时完全封杀第四分支。

### 支柱六：总合定理（Theorem 6A）

`cube_branch4_round23_master_obstruction` 将上述全部无条件、纯立方与极小反例十亿级障碍统一打包为单条接口定理。

---

## 4. Round 20 → Round 21 → Round 22 → Round 23 进展对比

| 维度 | Round 20（`k=3` 分支 4 初探） | Round 21（有效 ABC 纯内核） | Round 22（无条件有限性） | **Round 23（本轮：深度 Eisenstein & $\mathbb{Z}[\sqrt{-2}]$ 下降）** |
| :--- | :--- | :--- | :--- | :--- |
| 证明框架 | Bare Lean 4.33.1 | Bare Lean 4.33.1 | Lean 4.34.1 + Mathlib + OAI | **Bare Lean 4.33.1（纯内核，零 Mathlib/native_decide）** |
| 零极小性导体下界 | 仅单侧 $d_{\max} \ge 7$ | 仅单侧 $d_{\max} \ge 7$ | 无条件有限性（塔式上界） | **双侧 $d_{\max} \ge 7, d_{\min} \ge 11, d_a d_b \ge 77$ + 互素双素数** |
| 极小侧 $Q_1 = X^2+2$ 障碍 | 未涉及 | 未涉及 | 未涉及 | **完整 $\mathbb{Z}[\sqrt{-2}]$、Fermat–Euler 1770、Gauss 引理、2-adic $X^2+2=3^k$** |
| 纯立方 $w^2+w+1=y^3$ | 仅一般 Thue 形式 | — | — | **排除 $u=1$、$72 \mid w$ 或 $w+1$、$g_1(2w+1)^2=i_1 d_P^3$、3-full ABC 三元组** |
| 极小反例参数下界 $w$ | $w \ge 3{,}000$ | $w \ge 3{,}000$ | — | **$w \ge 10^9$（纯内核 333,333× 跃升！）** |
| 极小反例导体下界 | $d_{\max} \ge 78$ | $d_{\max} \ge 78$ | — | **$d_{\max} \ge 44{,}722$（7× 增益 $313{,}050$），$d_{\min} \ge 25{,}820$（$9\mid V'$ 为 $33{,}981$），$d_a d_b \ge 1.15 \times 10^9$** |
| 极小反例高度下界 | $> 1.16 \times 10^{22}$ | $> 1.16 \times 10^{22}$ | — | **$> 1.6 \times 10^{55}$（跨越 33 个数量级！）** |
| 封杀 `ExplicitABC 1 4 K` | — | $K \le 5{,}000$ | — | **$K \le 1{,}587{,}401{,}051$（提升 317,000×！）** |
| 封杀 `ExplicitABC 1 5 K` | — | $K \le 25{,}000$ | — | **$K \le 109{,}856{,}054{,}330$（提升 4,394,000×！）** |

---

## 5. Round 23 全部 21 条公理级主定理清单

全部定理位于 [CubeBranch4EisensteinDescent.lean](../../erdos366_bare/CubeBranch4EisensteinDescent.lean)（`namespace CubeBranch4EisensteinDescent`），全部经 `#print axioms` 核验仅依赖标准公理：

| # | 定理名称 | 行号 | 核心数学结论 | 公理依赖 |
| :-: | :--- | :-: | :--- | :--- |
| 1 | `z2_div_mod` | [L9501](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L9501) | $\mathbb{Z}[\sqrt{-2}]$ 精确带余除法 $N(r) < N(\beta)$ | 标准 |
| 2 | `z2_bezout` | [L9544](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L9544) | $\mathbb{Z}[\sqrt{-2}]$ Bézout 恒等式 | 标准 |
| 3 | `z2_unit_iff` | [L9568](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L9568) | $N(u)=1 \iff u = \pm 1$ | 标准 |
| 4 | `z2_coprime_pow_up_to_unit` | [L9767](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L9767) | $\mathbb{Z}[\sqrt{-2}]$ 互素共轭任意次幂提取 | 标准 |
| 5 | `prime_dvd_sq_add_two_mod_eight` | [L9882](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L9882) | 任意奇素数 $p \mid X^2+2 \implies p \equiv 1,3 \pmod 8$ | 标准 |
| 6 | `branch4_Q1_2full_away3_and_mod8_primes` | [L10005](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10005) | $4V'+3=(2w+1)^2+2$ 除 3 外 2-full 且 $p \ge 11, p \equiv 1,3 \pmod 8$ | 标准 |
| 7 | `fermat_euler_1770_sq_add_two_eq_cube` | [L10109](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10109) | $X^2+2 = y^3 \iff (X,y) = (5,3)$ | 标准 |
| 8 | `gauss_lemma_neg_two` | [L10250](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10250) | 初等 Gauss 引理 $p \mid (-2)^{(p-1)/2} - (-1)^{\lfloor p/4 \rfloor}$ | 标准 |
| 9 | `sq_add_two_ne_prime_pow_mod8_and_small` | [L10468](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10468) | $X^2+2 \ne y^{2r}, y^m\ (m \equiv 5,7 \bmod 8), y^{11}, y^{17}, y^{19}$ | 标准 |
| 10 | `ramanujan_nagell_sq_add_two_eq_three_pow` | [L10661](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10661) | 2-adic Ramanujan–Nagell：$X^2+2=3^k \iff (1,1) \lor (5,3)$ | 标准 |
| 11 | `branch4_Q1_not_power_and_forced_prime_ge11` | [L10817](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10817) | $4V'+3 \ne 3^k$ 且强制存在 $p \ge 11, p \equiv 1,3 \pmod 8, p^2 \mid 4V'+3$ | 标准 |
| 12 | `branch4_max_side_exact_padic_and_new_prime_transfer` | [L10978](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L10978) | $\operatorname{rad}(2w+1) \mid d_{\max}$ 及 7× 极大序导体增强 $49(2w+1) \le d_{\max}^2$ | 标准 |
| 13 | `branch4_min_side_exact_3adic_and_conductor_bounds` | [L11235](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L11235) | $h_1(4V'+3) \mid 9j_1 d_{\min}^3$（$9\mid V'$ 为 $3j_1$）、$d_{\min} \ge 11$、$4h_1^4 v_{\min}^3 < 729 d_{\min}^{10}$ | 标准 |
| 14 | `branch4_joint_two_sided_conductor_bounds` | [L11296](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L11296) | 双侧联合界、互素双素数 $p_1 p_2 \mid d_a d_b$、$d_a d_b \ge 77$ | 标准 |
| 15 | `branch4_pure_cube_eisenstein_thue_and_72_dvd` | [L11434](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L11434) | 纯立方 $w^2+w+1=y^3 \implies 72\mid w \lor 72\mid w+1$、$v_3(4V'+3)=1$、三次 Thue 与 $\max(|a|,|b|) \ge 11$ | 标准 |
| 16 | `branch4_pure_cube_exact_conductor_annihilation` | [L11788](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L11788) | $\gcd(g_{\max} i_{\max}, w^2+w+1)=1$、$a_{\max}' d_y^2 = y$、$g_1(2w+1)^2 = i_1 d_P^3$ | 标准 |
| 17 | `branch4_pure_cube_minimal_threefull_abc_triple` | [L11850](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L11850) | 极小纯立方 $\implies v_3(w(w+1))=2$ 且 $(|a|,|b|,|a-b|)$ 构成 3-full ABC 三元组 | 标准 |
| 18 | `branch4_minimal_w_ge_1e9` | [L12517](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L12517) | 极小反例纯内核 $w \ge 10^9$ 认证（零 `native_decide`） | 标准 |
| 19 | `branch4_minimal_billion_explosion` | [L12751](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L12751) | $d_{\max} \ge 44{,}722$（7×: $313{,}050$）、$d_{\min} \ge 25{,}820$（$9\mid V'$: $33{,}981$）、$d_a d_b \ge 1.15 \times 10^9$、$\max > 1.6 \times 10^{55}$ | 标准 |
| 20 | `branch4_minimal_explicit_abc_kills_billion` | [L12860](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L12860) | 封杀 `LogRadicalBoundInt 1 3` ($\le 1.6\times 10^{55}$) 及 `ExplicitABC 1 4/1 5` ($K \le 1.58\times 10^9 / 1.09\times 10^{11}$) | 标准 |
| 21 | `cube_branch4_round23_master_obstruction` | [L12914](../../erdos366_bare/CubeBranch4EisensteinDescent.lean#L12914) | Round 23 `k=3` 第四分支总合障碍定理 | 标准 |

---

## 6. 下一步最现实突破路线

1. **彻底关闭纯立方子分支 $w^2+w+1=y^3$（路线 B1 — 最高确定性突破）：**
   本轮 `branch4_pure_cube_eisenstein_thue_and_72_dvd` 已将纯立方情形无条件化简为经典三次循环 Thue 方程 $a^3 - 3a^2b + b^3 = -1$（或等价 $a^3 - 3ab^2 + b^3 = 1$）。Ljunggren (1942) 与 Baulin (1960) 证明了其全部整数解仅为平凡解及 $w = 18$（通过 $\mathbb{Q}(\cos(2\pi/9))$ 中的 Skolem 3-adic 幂级数方法即可纯初等机械化！）。在 Bare Lean 中形式化该 3-adic Skolem 证明即可**无条件彻底证伪 $w^2+w+1 = y^3$**，成为第四分支的首个完整无限族关闭定理！
2. **向 $k = 1$ 平方端点（Euler 1738 型）延伸（路线 B2）：**
   利用本轮已建好的完整纯整数 $\mathbb{Z}[\sqrt{-2}]$ 环与 2-adic 提升模板，同步推进 $k=1$ 端点分支与 $w^2+w+1$ 的 4次/5次 Thue 族。
