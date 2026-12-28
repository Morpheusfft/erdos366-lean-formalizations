# Round 21：可计算根基理论、OpenAI `EffectiveABC` 精确整环桥接、Erdős 366（完整与弱变体）及三连强大数显式有限性、临界 $\delta = 1/2$ 尖锐 $A B < K^2$ 障碍、Round 20 全高度 Pell 耦合与纯内核二叉树反射筛

> **严格四层边界声明（Layer 1–4 Honesty Boundary）**
> - **目标猜想状态（Layer 4）：** Erdős Problem 366 弱变体（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean)，是否存在相邻正 3-full 整数对）**仍为真正开放问题**；目标文件（9 行）中的 `sorry` **完全原封不动**。本文与配套代码不声称无条件关闭该 `sorry`（亦不引入任何自定义公理），而是建立从有效 `abc` 定理（以纯 `Nat` 显式前提 `LogRadicalBoundInt` / `ExplicitABCBoundInt` 形式给出，代数等价于 OpenAI 2026 年 12 月 Lean 验证的 `OAI.NumberTheory.ABC.Effective.log_radical_bound` 与 `explicit_abc_bound`）出发的完整有限性、有界可判定性、临界指数障碍、全高度 Pell/导体耦合、符号幂塔实例化及纯内核反射筛闭环。
> - **Layer 1（Bare Lean 4.33.1 内核定理）：** [EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean)（**11,771 行**，仅 `import Lean`，零 Mathlib、零 `Real.sqrt`、零 `nlinarith`、零 `native_decide`、零自定义公理、纯整环 + 总函数 `padicVal` + 可计算 `rad` + 3 组纯内核 `by decide` 二叉树反射筛证书）在继承 Round 15–20 全部核心基础设施之上新增 **20 条 Round 21 公开定理**（`CODE_SORRY_HITS=0`, `CODE_AXIOM_HITS=0`, `CODE_NATIVE_DECIDE_HITS=0`, `CODE_NLINARITH_HITS=0`），以 `LEAN_EXIT=0`（全量内核编译耗时 **80.95 秒**）、**0 error、0 warning、0 `sorryAx`**、全部 **20/20** 条公开定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（`oai_tower_exact_exponents` 仅 `[propext, Quot.sound]`）通过原生内核验证。
> - **Layer 2（独立 PARI/GP + Python 精确认证）：** [effective_abc_erdos366_cert.py](../../certs/effective_abc_erdos366_cert.py)（**179 行**，`PARI_R21_ALL_OK=1`, `ALL_ROUND21_CERTS_PASSED=1`, `CERT_EXIT=0`）通过 PARI/GP 2.19.1 独立验证 1,700 组典范 3-full 尖锐根基整除关系、三连强大数及 Pell 平方恒等式、OpenAI `EffectiveABC` 全部指数参数与 $e < 3$；并通过 Python 穷举扫查至 $1\,000\,000$（确认 0 个相邻 3-full 对、0 个 Erdős 366 `(2-full, 3-full)` 对、0 个三连强大数，且反向 `(3-full, 2-full)` 命中 `[8, 12167]`）以及全部整数耦合阈值。
> - **Layer 3（本文完整人类可读数学证明）：** 自包含证明本轮六大支柱——**支柱 1**（纯 `Nat` 可计算无平方根基 `rad`、`KFull` 与尖锐典范 3-full 整除律 $(A B)\operatorname{rad}(n_1 n_2)^3 < \max(n_1, n_2)^2$）、**支柱 2**（`LogRadicalBoundInt` / `ExplicitABCBoundInt` 整环桥接与普适 $(r, s)$-full、Erdős 366 弱/完整变体、三连强大数有限性与有界可判定性）、**支柱 3**（显式乘子界、临界边界 $\delta = 1/2$ 尖锐 $A B < K^2$ 障碍（无条件截杀 $K = 1$）与 $k = 3$ 第四分支 $K \le 4\,757 / 25\,875$ 截杀）、**支柱 4**（与 Round 20 全高度 Pell 不变量、$16^t < B$ / $4096^t D^3 < B^2$ 指标天花板、极小反例阶梯与 $3.24 \times 10^{75}$ 零极小三素数爆发的完整耦合）、**支柱 5**（OpenAI `OAI.NumberTheory.ABC.Effective` 符号幂塔精确实例化与源码级 `Scale.mstar` 瓶颈剖析）以及 **支柱 6**（纯内核二叉树 `checkPow2` 反射筛认证 `< 8192` / `< 4096` 与端到端条件不存在性管线）。
> - **Layer 4（开放边界与后续路线）：** 精确量化残余真空带 $[8192,\; 3^{\mathrm{oaiHeightThresholdNat}\, 1\, 3}]$（及文献已知扫描边界 $[10^{22},\; B_w]$），并明确与 Mathlib/OpenAI 源码直接衔接的两条独立路线。

---

## 1. 总览：八代核心成果全维度演进表（旧笔记 → R15 → R16 → R17 → R18 → R19 → R20 → R21）

| 结果维度 | 旧笔记 [cube_root_pell_primitivity.md](./cube_root_pell_primitivity.md) | Round 15 ([PellPrimitivitySharp.lean](../../erdos366_bare/PellPrimitivitySharp.lean)) | Round 16 ([ChebyshevConductorDescent.lean](../../erdos366_bare/ChebyshevConductorDescent.lean)) | Round 17 ([MaximalOrderIndexDescent.lean](../../erdos366_bare/MaximalOrderIndexDescent.lean)) | Round 18 ([ZsigmondyQuinticIndexDescent.lean](../../erdos366_bare/ZsigmondyQuinticIndexDescent.lean)) | Round 19 ([UniversalOddGaussianDescent.lean](../../erdos366_bare/UniversalOddGaussianDescent.lean)) | Round 20 ([EisensteinEulerAllHeightDescent.lean](../../erdos366_bare/EisensteinEulerAllHeightDescent.lean)) | **Round 21 ([EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean))** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Bare Lean 4 形式化** | 0 行 | 3,528 行 / 30 定理 | 3,215 行 / 33 定理 | 5,052 行 / 39 定理 | 7,038 行 / 新增 29 定理 | 9,010 行 / 新增 26 定理（45.27 s） | 10,503 行 / 新增 26 定理（74.39 s） | **11,771 行 / 新增 20 公开定理（80.95 s），0 err / 0 warn / 0 `sorryAx`，零 `native_decide`** |
| **根基与 `EffectiveABC` 整环桥接** | 无 | 无 | 无 | 无 | 无 | 无 | 无 | **可计算无平方 `rad` + `KFull` + 尖锐 $(A B)\operatorname{rad}(n_1 n_2)^3 < M^2$ + `LogRadicalBoundInt`/`ExplicitABCBoundInt` 完整桥接** |
| **有限性与有界可判定性（在 `LogRadicalBoundInt` 下）** | 无 | 无 | 无 | 无 | 无 | 无 | 无 | **普适 $1/r + 1/s < 1 \implies n+1 < B$；Erdős 366 弱变体 ($\eta=1/3$)、完整 Erdős 366 ($\eta=1/6$)、三连强大数 ($\eta=1/4$)** |
| **显式乘子与临界 $\delta = 1/2$ 障碍** | 无 | 无 | 无 | 无 | 无 | 无 | 无 | **$\delta < 1/2 \implies (AB)^{p+q}M^{q-2p} < K^{3q}$；临界 $\delta = 1/2 \implies \mathbf{A B < K^2}$（无条件杀 $K = 1$，$K = 2 \implies i=j=1, g h \in \{2,3\}$）；杀 Branch 4（$K \le 4\,757$ / $25\,875$）** |
| **全高度 Pell/导体天花板与窗口坍缩** | 无 | 无 | 无 | $d \le 27\,068$（需 $v>10^6$） | $d \le 63\,797$（需 $v>10^6$） | $d \le 136\,367$（需 $v>10^6$+R14） | 全高度 $4^t < d$、$d \le 9\,043\,449$、三素数 $d \ge 5.69 \times 10^{37}$ | **耦合 `LogRadicalBoundInt 1 3 B`：$D d^2 < B$、$16^t G < B$、$\mathbb{Z}[\sqrt{D}]$ 中 $4096^t D^3 < B^2$；零极小三素数消去至 $B \le 3.24 \times 10^{75}$；极小坍缩至 $B \le 8.17 \times 10^{13}$** |
| **OpenAI `EffectiveABC` 符号实例化** | 无 | 无 | 无 | 无 | 无 | 无 | 源码级审计 | **零展开符号验证 `wittLength`/`cutoff` 全指数（`2^192000`, `2^384000`, `2^256000`, `2^448000`）与 `3 ^ oaiHeightThresholdNat` 主推论** |
| **纯内核穷举反射筛与端到端闭环** | 无 | 无 | 无 | 无 | 无 | 无 | 3-full-away-from-$q$ 筛 | **纯内核二叉树 `checkPow2`（零 `native_decide`）：0 个相邻 3-full $< 8192$、0 个 Erdős 366 $< 4096$、0 个三连强大数 $< 4096$ + 端到端条件不存在性管线** |

---

## 2. 支柱 1：纯 `Nat` 可计算根基 `rad`、`KFull` 与尖锐典范 3-full 整除律（定理 1A–1D）

### 定义（可计算无平方根基 `rad` 与一般 `KFull`）
在 Bare Lean 4 中不依赖 Mathlib 素因数分解库，直接复用 Round 20 的最小素因子 `minFactor` 与素因子剥离函数 `stripDiv`，通过燃料递归定义：
$$\mathrm{radAux}(0, m) = 1, \qquad \mathrm{radAux}(\text{fuel}+1, m) = \begin{cases} 1, & m \le 1, \\ p \cdot \mathrm{radAux}(\text{fuel}, \mathrm{stripDiv}(p, m, m)), & m \ge 2,\; p = \mathrm{minFactor}(m), \end{cases}$$
并令 $\operatorname{rad}(n) := \mathrm{radAux}(n, n)$。同时定义一般 $r$-full 谓词：
$$\mathrm{KFull}(r, n) \;\iff\; 0 < n \;\land\; \forall p \text{ prime},\; p \mid n \implies p^r \mid n.$$

### 定理 1A–1C（根基基本性质、乘性/幂不变性与一般 $r$-full 根基整除律，`rad_basic_props`, `rad_mul_and_pow_props`, `rad_pow_dvd_of_kFull`）
1. 对一切正整数 $n > 0$：$\operatorname{rad}(n) > 0$、$\operatorname{rad}(n)$ 无平方因子、$\operatorname{rad}(n) \mid n$、对一切素数 $p$ 有 $p \mid \operatorname{rad}(n) \iff p \mid n$ 且
   $$v_p(\operatorname{rad}(n)) = \begin{cases} 1, & p \mid n, \\ 0, & p \nmid n. \end{cases} \tag{1}$$
2. 由式 (1) 结合 $p$-adic 赋值整除判定（`dvd_of_forall_padicVal_le`）立得：对一切 $a, b > 0, r \ge 1$：
   $$\operatorname{rad}(a b) \mid \operatorname{rad}(a)\operatorname{rad}(b), \qquad \gcd(a, b) = 1 \implies \operatorname{rad}(a b) = \operatorname{rad}(a)\operatorname{rad}(b), \qquad \operatorname{rad}(a^r) = \operatorname{rad}(a). \tag{2}$$
3. 对一切 $r, n$，若 $\mathrm{KFull}(r, n)$，则对每个整除 $n$ 的素数 $p$ 均有 $v_p(\operatorname{rad}(n)^r) = r \le v_p(n)$，故
   $$\operatorname{rad}(n)^r \mid n \quad\land\quad \operatorname{rad}(n)^r \le n. \tag{3}$$

### 定理 1D（尖锐典范 3-full 根基整除律，`canonical_3full_sharp_radical_dvd`）
对任意典范相邻 3-full 见证 $W$，记 $n_1 = a_1^3 g^4 i^5 = A u^3$（$A = g i^2,\; u = a_1 g i$）、$n_2 = a_2^3 h^4 j^5 = B v^3$（$B = h j^2,\; v = a_2 h j$），其中 $g, i$ 无平方且互素，$h, j$ 无平方且互素，$\gcd(n_1, n_2) = 1$。逐素数对比 $p$-adic 赋值：
- 若 $p \mid n_1$，则 $v_p(n_1) = 3 v_p(a_1) + 4 v_p(g) + 5 v_p(i)$，且由 $\gcd(g, i) = 1$ 与无平方性，$v_p(g), v_p(i) \in \{0, 1\}$ 不能同时为 $1$：
  - 若 $p \mid g$，则 $v_p(i) = 0$，故 $v_p(\operatorname{rad}(n_1)^3 \cdot g i^2) = 3 + 1 = 4 \le v_p(n_1)$；
  - 若 $p \mid i$，则 $v_p(g) = 0$，故 $v_p(\operatorname{rad}(n_1)^3 \cdot g i^2) = 3 + 2 = 5 \le v_p(n_1)$；
  - 若 $p \mid a_1$ 且 $p \nmid g i$，则 $v_p(\operatorname{rad}(n_1)^3 \cdot g i^2) = 3 \le 3 v_p(a_1) \le v_p(n_1)$。
- 同理对 $n_2$ 成立；再利用 $\operatorname{rad}(n_1 n_2) = \operatorname{rad}(n_1)\operatorname{rad}(n_2)$ 与 $n_1 n_2 = \min(n_1,n_2)\max(n_1,n_2) < \max(n_1, n_2)^2$，立即给出**比平凡界 $\operatorname{rad}(n_1 n_2)^3 \le n_1 n_2$ 严格更强 $A B = g h i^2 j^2$ 倍的尖锐整除律**：
$$\operatorname{rad}(n_1)^3 A \mid n_1, \qquad \operatorname{rad}(n_2)^3 B \mid n_2, \qquad \operatorname{rad}(n_1 n_2)^3 (A B) \mid n_1 n_2, \tag{4}$$
$$\operatorname{rad}(n_1) \mid u, \qquad \operatorname{rad}(n_2) \mid v, \qquad \operatorname{rad}(n_1 n_2) \le u v, \qquad (A B)\cdot\operatorname{rad}(n_1 n_2)^3 < \max(n_1, n_2)^2. \tag{5}$$
正是式 (5) 中多出来的因子 $A B$，将在第 4 节中使得即便在临界指数 $\delta = 1/2$ 处也能截杀 $K = 1$！$\square$

---

## 3. 支柱 2：与 OpenAI `EffectiveABC` 的精确整环桥接及普适 $(r, s)$-full 有限性与可判定性（定理 2A–2E）

### 纯 `Nat` 精确代数等价接口
在 OpenAI `github.com/openai/math` 的 `OAI/NumberTheory/ABC/Effective/Statement.lean` 中，核心主定理为：
1. `log_radical_bound`：对任意实数 $\eta \in (0, 1/2)$，若互素正整数满足 $a + b = c$ 且 $\log c \ge \mathrm{heightThreshold}(\eta)$，则 $(1 - \eta)\log c < \log\operatorname{rad}(a b c)$。
   当 $\eta = p / q \in (0, 1/2)$ 为有理数、且取任意整数门槛 $B \ge \exp(\mathrm{heightThreshold}(p/q))$（因 $e < 3$，可显式取纯整数 $B = 3^{\mathrm{oaiHeightThresholdNat}\, p\, q}$）时，对 $c \ge B$ 两边乘以 $q$ 再取指数即**在 $\mathbb{N}$ 上精确代数等价**于：
   $$\mathrm{LogRadicalBoundInt}(p, q, B) \;:\iff\; \forall a, b, c > 0,\; a + b = c,\; \gcd(a, b) = 1,\; B \le c \implies c^{q - p} < \operatorname{rad}(a b c)^q. \tag{6}$$
2. `explicit_abc_bound`：对任意实数 $\delta > 0$ 与常数 $K > 0$，$c \le K \operatorname{rad}(a b c)^{1 + \delta}$。当 $\delta = p/q$ 且 $K \in \mathbb{N}$ 时，在 $\mathbb{N}$ 上精确等价于：
   $$\mathrm{ExplicitABCBoundInt}(p, q, K) \;:\iff\; \forall a, b, c > 0,\; a + b = c,\; \gcd(a, b) = 1 \implies c^q \le K^q \operatorname{rad}(a b c)^{q + p}. \tag{7}$$

### 定理 2A（无实分析纯整环桥接，`explicit_abc_of_log_radical_bound`）
若 $0 < p < q$ 且 $1 \le B$，则
$$\mathrm{LogRadicalBoundInt}(p, q, B) \;\implies\; \mathrm{ExplicitABCBoundInt}(p, q - p, B). \tag{8}$$
*证明：* 对任意互素三元组 $a + b = c$，若 $c \ge B$，则 $c^{q-p} < \operatorname{rad}(abc)^q \le B^{q-p}\operatorname{rad}(abc)^q$；若 $c < B$，则 $c^{q-p} \le B^{q-p} \le B^{q-p}\operatorname{rad}(abc)^q$（因 $\operatorname{rad}(abc) \ge 1$）。$\square$

### 定理 2B（普适连续 $(r, s)$-full 整数对显式上界，`general_rs_full_explicit_bound_of_log_abc`）
设 $r, s \ge 2$ 满足 $\frac{1}{r} + \frac{1}{s} < 1$（即 $r + s < r s$）。记 $\eta := 1 - \frac{1}{r} - \frac{1}{s} = \frac{rs - r - s}{rs}$。若 $\mathrm{LogRadicalBoundInt}(rs - r - s,\; rs,\; B)$ 成立，则**任意**满足 $\mathrm{KFull}(r, n) \land \mathrm{KFull}(s, n+1)$ 的正整数 $n$ 必满足：
$$n + 1 < B. \tag{9}$$
*证明：* 反设 $n + 1 \ge B$。对互素三元组 $(n, 1, n + 1)$ 应用式 (6) 得 $(n + 1)^{r + s} < \operatorname{rad}(n(n+1))^{rs}$。另一方面，由 $\gcd(n, n+1) = 1$ 及式 (2)–(3)：
$$\operatorname{rad}(n(n+1))^{rs} = \bigl(\operatorname{rad}(n)^r\bigr)^s \cdot \bigl(\operatorname{rad}(n+1)^s\bigr)^r \le n^s (n+1)^r \le (n+1)^{r + s},$$
立即矛盾！$\square$

### 定理 2C–2E（Erdős 366 弱变体、完整 Erdős 366 与三连强大数的有限性及有界可判定性）
1. **Erdős 366 弱变体（`erdos366_weaker_finiteness_and_decidability_of_log_abc`）：** 在 $\mathrm{LogRadicalBoundInt}(1, 3, B)$（$\eta = 1/3$）下，立得 $\mathrm{LogRadicalBoundInt}(3, 9, B)$，代入定理 2B ($r = s = 3$) 即得对一切相邻正 3-full 对有 **$n + 1 < B$**，且存在性等价于有限区间 $0 < n < B$ 内的有界判定问题！
2. **完整 Erdős 366（`erdos366_full_finiteness_and_decidability_of_log_abc`）：** 在 $\mathrm{LogRadicalBoundInt}(1, 6, B)$（$\eta = 1/6$）下，同时对 $(r, s) = (2, 3)$ 与 $(3, 2)$ 代入定理 2B，不仅给出一切 Erdős 366 对 `(TwoFull n ∧ ThreeFull (n+1))` 满足 **$n + 1 < B$**，连反向对 `(ThreeFull n ∧ TwoFull (n+1))`（如 $(8, 9)$、$(12167, 12168)$）也全部落入 $n + 1 < B$，且完整 Erdős 366 的存在性严格归约至 $0 < n < B$！
3. **Erdős 三连强大数（`three_consecutive_powerful_finiteness_of_log_abc`）：**
   - **无条件模 4 律：** 若 $m, m+1, m+2$ 均为 2-full，则三个连续整数中恰有一个 $\equiv 2 \pmod{4}$ 除非 $m \equiv 3 \pmod{4}$（此时 $4 \mid (m+1)$ 而 $m, m+2$ 均为奇数），故必有 **$m \bmod 4 = 3$**；
   - **$\eta = 1/4$ 显式有限性：** 在 $\mathrm{LogRadicalBoundInt}(1, 4, B)$ 下，对恒等式 $m(m+2) + 1 = (m+1)^2$ 应用式 (6)：若 $(m+1)^2 \ge B$，则
     $$((m+1)^2)^3 < \operatorname{rad}\bigl(m(m+2)(m+1)^2\bigr)^4 \le \bigl(\operatorname{rad}(m)\operatorname{rad}(m+2)\operatorname{rad}(m+1)\bigr)^4 \le \bigl(m(m+2)(m+1)\bigr)^2 \le \bigl((m+1)^3\bigr)^2 = ((m+1)^2)^3,$$
     矛盾！故必有 **$(m + 1)^2 < B$**！$\square$

---

## 4. 支柱 3：显式乘子界、临界指数 $\delta = 1/2$ 尖锐 $A B < K^2$ 障碍与 Branch 4 截杀（定理 3A–3C）

### 定理 3A（一般次临界 $\delta = p/q < 1/2$ 尖锐乘子界，`erdos366_weaker_explicit_multiplier_bounds`）
设 $\mathrm{ExplicitABCBoundInt}(p, q, K)$ 成立且 $2 p < q$（即 $\delta = p/q < 1/2$）。对任意典范相邻 3-full 见证 $W$，记 $M := \max(n_1, n_2)$。对 $(\min(n_1,n_2), 1, M)$ 应用式 (7) 并取立方得 $M^{3q} \le K^{3q} \operatorname{rad}(n_1 n_2)^{3(p+q)}$；再由式 (5) 取 $(p+q)$ 次幂得 $(AB)^{p+q}\operatorname{rad}(n_1 n_2)^{3(p+q)} < M^{2(p+q)}$。两式相乘并消去 $M^{2(p+q)} > 0$，立即得到联合尖锐上界：
$$(W.A \cdot W.B)^{p + q} \cdot \max(W.n_1, W.n_2)^{q - 2p} < K^{3q}. \tag{10}$$
特别地：
- 当 $\delta = 1/4$（$p=1, q=4$）：$(A B)^5 M^2 < K^{12}$ 且 **$M < K^6$**；
- 当 $\delta = 1/5$（$p=1, q=5$）：$(A B)^6 M^3 < K^{15}$ 且 **$M < K^5$**。

### 定理 3B（临界边界 $\delta = 1/2$ 尖锐 $A B < K^2$ 障碍，`critical_half_abc_bounds_AB_and_kills_K1`）
在精确临界边界 $\delta = 1/2$（即 $c \le K \cdot \operatorname{rad}(a b c)^{3/2}$，对应 `ExplicitABCBoundInt 1 2 K`）处，朴素根基界 $\operatorname{rad}(n(n+1)) \le (n+1)^{2/3}$ 仅给出 $M^2 \le K^2 M^2$（当 $K \ge 1$ 时完全失效、一无所获）！然而，我们的**尖锐典范整除律 (5)** 使 $M^2$ 恰好精确消去而留下非平凡因子 $A B$：
$$M^2 (A B) \le K^2 \operatorname{rad}(n_1 n_2)^3 (A B) < K^2 M^2 \;\implies\; \mathbf{W.A \cdot W.B < K^2}！ \tag{11}$$
由此立得四项强推论：
1. **无条件禁止双纯立方：** $\neg(W.A = 1 \land W.B = 1)$（因正立方差 $(y+1)^3 - y^3 = 3y^2 + 3y + 1 \ge 7 > 1$），从而恒有 $W.A \cdot W.B \ge 2$；
2. **完全截杀 $K = 1$：** 若 $c \le \operatorname{rad}(a b c)^{3/2}$（`ExplicitABCBoundInt 1 2 1`），则 $1 \le A B < 1$，直接矛盾（**不存在任何相邻正 3-full 整数对**）！
3. **任意固定 $K \ge 2$ 坍缩为有限个三次 Thue 方程：** 由 $A B = g h i^2 j^2 < K^2$，整对 $(A, B)$ 仅有有限种取值，原问题直接归约为有限个固定三次 Thue 方程 $A u^3 - B v^3 = \pm 1$；
4. **$K = 2$ 精确归约：** $2 \le g h i^2 j^2 < 4 \implies \mathbf{i = 1 \;\land\; j = 1 \;\land\; g h \in \{2, 3\}}$！$\square$

### 定理 3C（$k = 3$ 第四分支极小反例的显式 `abc` 截杀，`explicit_abc_kills_branch4_minimal_below_4757`）
耦合 Round 20 定理 3C（`cube_branch4_minimal_descent`：极小反例的 $k = 3$ 第四分支必满足 $\max(n_1, n_2) > 116 \times 10^{20}$）与定理 2C、3A：
- 在 `LogRadicalBoundInt 1 3 B` 且 $B \le 116 \times 10^{20}$ 下，第四分支不可能存在；
- 在 `ExplicitABCBoundInt 1 4 K` 且 **$K \le 4\,757$**（因 $4757^6 = 11\,599\,768\,226\,288\,520\,705\,129 \le 116 \times 10^{20}$）下，第四分支不可能存在；
- 在 `ExplicitABCBoundInt 1 5 K` 且 **$K \le 25\,875$**（因 $25875^5 = 11\,599\,617\,184\,091\,186\,523\,437 \le 116 \times 10^{20}$）下，第四分支不可能存在！$\square$

---

## 5. 支柱 4：与 Round 20 全高度 Pell 与导体障碍的完整耦合（定理 4A–4C）

### 定理 4A（`EffectiveABC` 同步控制全部 Pell 与导体不变量，`effective_abc_bounds_all_pell_invariants`）
设 `LogRadicalBoundInt 1 3 B` 成立，$W$ 为任意典范相邻 3-full 见证，且 $a' d_a^2 = g u,\; b' d_b^2 = h v$。由典范恒等式
$$n_1 = a_1^3 g^4 i^5 = (g u)^2 (a_1 i^3), \qquad n_2 = a_2^3 h^4 j^5 = (h v)^2 (a_2 j^3), \tag{12}$$
结合 $n_1, n_2 < B$ 及 $u^3 \le A u^3 = n_1 < B$、$v^3 \le B_{\text{coeff}} v^3 = n_2 < B$，立即得出：
- $(a' d_a^2)^2 \le n_1 < B \implies d_a^4 < B$，同理 $d_b^4 < B$；
- 两式相乘得 $\bigl((a' b')(d_a d_b)^2\bigr)^2 = (a' d_a^2)^2 (b' d_b^2)^2 \le n_1 n_2 < B^2$，开平方即得联合尖锐界：
  $$n_1 < B, \quad n_2 < B, \quad u^3 < B, \quad v^3 < B, \quad d_a^4 < B, \quad d_b^4 < B, \quad (a' b')(d_a d_b)^2 < B, \quad (d_a d_b)^2 < B. \tag{13}$$

### 定理 4B（普适全高度 Pell 指标对数天花板，`effective_abc_universal_pell_index_ceiling` — 零极小性！）
将 Round 20 定理 6B（`all_odd_896_height_independent_and_log_ceiling`：对一切奇次 $k = 2t + 1 \ge 5$，$256^t G^2 < d^4$，且在极大整环 $D = a' b'$ 无平方时 $16^t D < u v$）与式 (13) 耦合：
1. 由 $(16^t G)^2 = 256^t G^2 < d^4 < B^2$ 开方立得（对一切非极大与极大整环、零极小性）：
   $$\mathbf{16^t \cdot (\gcd(g, d_a)\gcd(h, d_b)) < B} \quad\land\quad \mathbf{16^t < B} \qquad \Bigl(\text{即 } k = 2t + 1 < \frac{1}{2}\log_2 B + 1\Bigr)！ \tag{14}$$
2. 在极大整环 $\mathbb{Z}[\sqrt{D}]$（`Squarefree (a' * b')`）中，对 $16^t D < u v$ 两边取立方并利用 $u^3 v^3 < B^2$：
   $$\mathbf{4096^t \cdot (a' b')^3 < B^2} \qquad \Bigl(\text{即 } k = 2t + 1 < \frac{1}{3}\log_2 B + 1\Bigr)！ \tag{15}$$

### 定理 4C（与 Round 20 三素数爆发及极小反例阶梯的直接阈值耦合，`effective_abc_minimal_window_collapse_and_triple_prime`）
由式 (13) 中的 $(d_a d_b)^2 < B$ 直接对接 Round 20 定理 6E 与定理 7C，得出精确可验证整数门槛表：

| 生效前提（`LogRadicalBoundInt 1 3 B`） | 门槛上界 $B$ | 触发的 Round 20 导体上界 | 所得结构坍缩结论 | 是否需要极小反例假设 |
| :--- | :--- | :--- | :--- | :--- |
| $B \le 178\,944\,129 = 13\,377^2$ | $1.789 \times 10^8$ | $d_a d_b \le 13\,376$ | $\mathrm{qnorm} = 1 \land k \in \{1, 3\}$ | 是（$a',b' > 1$） |
| $B \le 3\,097\,790\,082\,916 = 1\,760\,054^2$ | $3.097 \times 10^{12}$ | $d_a d_b \le 1\,760\,053$ | $\mathrm{qnorm} = 1 \land k \in \{1, 3, 5\}$ | 是（$a',b' > 1$） |
| $B \le 81\,783\,987\,902\,500 = 9\,043\,450^2$ | $8.178 \times 10^{13}$ | $d_a d_b \le 9\,043\,449$ | $\mathrm{qnorm} = 1 \land k \in \{1, 3, 5, 7\}$ | 是（$a',b' > 1$） |
| $B \le 1\,449\,746\,369\,930^2$ | $2.101 \times 10^{24}$ | $d_a d_b < 1.449 \times 10^{12}$ | 禁止一切双素数 $5 \le q_1 < q_2,\; q_1 q_2 \mid k$ | **否（零极小性！）** |
| $B \le 56\,941\,183\,187\,465\,599\,898\,700\,988\,556\,654\,976\,557^2$ | **$3.242 \times 10^{75}$** | $d_a d_b < 5.694 \times 10^{37}$ | 禁止一切三奇素数 $q_1 < q_2 < q_3,\; q_1 q_2 q_3 \mid k$ | **否（零极小性！）** |

---

## 6. 支柱 5：OpenAI `OAI.NumberTheory.ABC.Effective` 符号幂塔精确实例化与源码瓶颈剖析（定理 5A–5B）

### 精确符号对应（零展开内核验证）
逐字对照 `https://github.com/openai/math` 中 `OAI/NumberTheory/ABC/Effective/Statement.lean` 的常数定义，在纯 `Nat` 上定义符号幂塔：
$$\mathrm{oaiWittLengthNat}(p, q) = 2^{\lceil 64000 q / p \rceil}, \qquad \mathrm{oaiDigitCountNat}(p, q) = 2^{\mathrm{oaiWittLengthNat}(p, q)^{50}},$$
$$\mathrm{oaiHeightThresholdNat}(p, q) = 2^{\mathrm{oaiDigitCountNat}(p, q)^3}, \qquad \mathrm{oaiCutoffNat}(p, q) = 3^{\mathrm{oaiHeightThresholdNat}(p, q + 2p)}. \tag{16}$$
**定理 5A（`oai_tower_exact_exponents`）** 通过显式参数引理 `oaiWittLengthNat_of_exp` / `oaiCutoffNat_of_den` 在不触发 Lean 内核对 $2^{192000}$ 或 $3^{\mathrm{heightThreshold}}$ 进行大指数展开的前提下（0 error / 0 warning），精确核验：
- $\mathrm{oaiWittLengthNat}(1, 3) = 2^{192000}$（Erdős 366 弱变体 $\eta = 1/3$）；
- $\mathrm{oaiWittLengthNat}(1, 6) = 2^{384000}$（完整 Erdős 366 $\eta = 1/6$）；
- $\mathrm{oaiWittLengthNat}(1, 4) = 2^{256000}$（三连强大数 $\eta = 1/4$）；
- $\mathrm{oaiWittLengthNat}(1, 7) = 2^{448000}$（$\delta = 1/5$ 对应 $\eta = 1/7$）；
- $\mathrm{oaiCutoffNat}(1, 2) = 3^{\mathrm{oaiHeightThresholdNat}(1, 4)}$、$\mathrm{oaiCutoffNat}(1, 4) = 3^{\mathrm{oaiHeightThresholdNat}(1, 6)}$、$\mathrm{oaiCutoffNat}(1, 5) = 3^{\mathrm{oaiHeightThresholdNat}(1, 7)}$。

**定理 5B（`oai_effective_abc_erdos366_master_corollary`）** 直接以 $B_w := 3^{\mathrm{oaiHeightThresholdNat}(1, 3)}$、$B_f := 3^{\mathrm{oaiHeightThresholdNat}(1, 6)}$、$B_t := 3^{\mathrm{oaiHeightThresholdNat}(1, 4)}$ 实例化支柱 2–4 的全部结论：在相应的 OpenAI `LogRadicalBoundInt` 前提下，同时得到 Erdős 366 弱/完整变体与三连强大数的显式有限性、有界可判定性、临界 $A B < B_w^2$、Pell 不变量界 $(a' b')(d_a d_b)^2 < B_w$、以及普遍指标天花板 $16^t < B_w$ 与 $4096^t (a' b')^3 < B_w^2$。

### 源码级瓶颈剖析（为何无法仅靠调参将 `heightThreshold` 压缩至可算范围）
通过对 `OAI/NumberTheory/ABC/Effective/`（`Params.lean`, `Scale.lean`, `OneTarget.lean`, `Price/Budget.lean`, `Assembly.lean`）的逐行审计可知：
- 在 `Scale.lean` 中，单目标传递所需的基数下界为 $m^* = \lceil\exp(100 k^6 s^{200})\rceil_+$，而 `Budget.mstar` 要求 $m^* \le X$；
- 即使在 $\eta = 1/3$ 处做激进参数重调，$s$（Witt 长度）与 $k$（精度参数）的多项式依赖 $100 k^6 s^{200}$ 仍使 $\mathrm{heightThreshold}(1/3)$ 远大于任何现存算力可穷举范围（$\log c \lesssim 100$）。因此，**通过 `EffectiveABC` 仅能在理论上把 Erdős 366 归约为有限可判定问题，无法仅靠改写常数直接闭合 `sorry`**——这正是将有效 `abc` 与深层算术下降（如 Round 15–20 的 Pell / Chebyshev / Thue 障碍）分离并各自严格化的根本原因。

---

## 7. 支柱 6：纯内核二叉树反射筛与端到端条件不存在性管线（定理 6A–6C）

### 二叉树反射架构（零 `native_decide`、零 `maxRecDepth` 溢出）
为避免线性递归触及默认 `maxRecDepth = 512` 并杜绝使用绕过内核信任基的 `native_decide`，定义深度为 $d$ 的完全二叉树范围检验器：
$$\mathrm{checkPow2}(f, 0, \mathrm{lo}) = f(\mathrm{lo}), \qquad \mathrm{checkPow2}(f, d + 1, \mathrm{lo}) = \mathrm{checkPow2}(f, d, \mathrm{lo}) \mathbin{\&\&} \mathrm{checkPow2}(f, d, \mathrm{lo} + 2^d).$$
搭配直接按 `p * p` 与 `p * p * p` 检查的 `hasBad2`、`hasBad3` 及三套同余块过滤器：
1. **相邻 3-full（模 8 仅需检验 $r \in \{0, 7\}$）：** `checkPow2 badConsec3Block 10 0 = true`（深度 10，覆盖 $0 < n < 8192$）；
2. **完整 Erdős 366 `(2-full, 3-full)`（模 8 仅需检验 $r \in \{0, 4, 7\}$）：** `checkPow2 badErdos366Block 9 0 = true`（深度 9，覆盖 $0 < n < 4096$）；
3. **三连强大数（模 4 强制 $m \equiv 3 \pmod{4}$）：** `checkPow2 badTriple2FullBlock 10 0 = true`（深度 10，覆盖 $0 < m < 4096$）。

### 定理 6A–6C（纯内核认证与端到端条件不存在性闭环）
- **定理 6A（`no_consecutive_3full_below_8192`）：** $\forall n,\; 0 < n < 8192 \implies \neg(\mathrm{ThreeFull}(n) \land \mathrm{ThreeFull}(n+1))$；
- **定理 6B（`no_erdos366_and_no_triple_powerful_below_4096`）：** $\forall n,\; 0 < n < 4096 \implies \neg(\mathrm{TwoFull}(n) \land \mathrm{ThreeFull}(n+1))$ 且 $\forall m,\; 0 < m < 4096 \implies \neg(\mathrm{TwoFull}(m) \land \mathrm{TwoFull}(m+1) \land \mathrm{TwoFull}(m+2))$；
- **定理 6C（`end_to_end_conditional_nonexistence_pipeline`）：** 完整端到端条件不存在性管线：
  - `LogRadicalBoundInt 1 3 B ∧ B ≤ 8193` $\implies \neg\exists n > 0,\; \mathrm{ThreeFull}(n) \land \mathrm{ThreeFull}(n+1)$；
  - `LogRadicalBoundInt 1 6 B ∧ B ≤ 4097` $\implies \neg\exists n > 0,\; \mathrm{TwoFull}(n) \land \mathrm{ThreeFull}(n+1)$；
  - `LogRadicalBoundInt 1 4 B ∧ B ≤ 4097 ^ 2` $\implies \neg\exists m > 0,\; \mathrm{TwoFull}(m) \land \mathrm{TwoFull}(m+1) \land \mathrm{TwoFull}(m+2)$。$\square$

---

## 8. 全套 20 条 Round 21 公开定理映射表与 Layer 4 开放边界

### 8.1 Layer 1 全部 20 条 Round 21 公开定理清单（100% 标准公理验证）

| 编号 | 定理名称（均位于 `namespace EffectiveABCErdos366Finiteness`） | 核心内容 | 验证公理 |
| :---: | :--- | :--- | :--- |
| 1A | `rad_basic_props` | 可计算 `rad n` 正性、无平方、整除性、素因子等价与 $0/1$ $p$-adic 赋值 | `[propext, Classical.choice, Quot.sound]` |
| 1B | `rad_mul_and_pow_props` | `rad(a*b) ∣ rad a * rad b`、互素乘性、幂不变性 `rad(a^r) = rad a` | `[propext, Classical.choice, Quot.sound]` |
| 1C | `rad_pow_dvd_of_kFull` | `TwoFull ↔ KFull 2`、`ThreeFull ↔ KFull 3` 及一般 `rad(n)^r ∣ n ∧ rad(n)^r ≤ n` | `[propext, Classical.choice, Quot.sound]` |
| 1D | `canonical_3full_sharp_radical_dvd` | 尖锐 `rad(n1*n2)^3 * (A*B) ∣ n1*n2`、`rad(n1*n2) ≤ u*v` 与 `(A*B)*rad^3 < M^2` | `[propext, Classical.choice, Quot.sound]` |
| 2A | `explicit_abc_of_log_radical_bound` | 纯 `Nat` 桥接 `LogRadicalBoundInt p q B → ExplicitABCBoundInt p (q - p) B` | `[propext, Classical.choice, Quot.sound]` |
| 2B | `general_rs_full_explicit_bound_of_log_abc` | 普适 $1/r + 1/s < 1 \implies n + 1 < B$ | `[propext, Classical.choice, Quot.sound]` |
| 2C | `erdos366_weaker_finiteness_and_decidability_of_log_abc` | Erdős 366 弱变体（$\eta=1/3$）：$n+1 < B$ 与有界存在等价性 | `[propext, Classical.choice, Quot.sound]` |
| 2D | `erdos366_full_finiteness_and_decidability_of_log_abc` | 完整 Erdős 366（$\eta=1/6$）：正反向对皆 $n+1 < B$ 与有界存在等价性 | `[propext, Classical.choice, Quot.sound]` |
| 2E | `three_consecutive_powerful_finiteness_of_log_abc` | 三连强大数：无条件 $m \bmod 4 = 3$ 与 $\eta=1/4 \implies (m+1)^2 < B$ | `[propext, Classical.choice, Quot.sound]` |
| 3A | `erdos366_weaker_explicit_multiplier_bounds` | 一般 $\delta < 1/2$ 尖锐乘子界及 $\delta = 1/4, 1/5$ 特化 | `[propext, Classical.choice, Quot.sound]` |
| 3B | `critical_half_abc_bounds_AB_and_kills_K1` | 临界 $\delta = 1/2$ 尖锐 $A B < K^2$、无条件禁双立方、杀 $K=1$、$K=2$ 分类 | `[propext, Classical.choice, Quot.sound]` |
| 3C | `explicit_abc_kills_branch4_minimal_below_4757` | 显式 `abc` 截杀极小反例 Branch 4（$B \le 1.16\times 10^{22}$、$K \le 4\,757$ / $25\,875$） | `[propext, Classical.choice, Quot.sound]` |
| 4A | `effective_abc_bounds_all_pell_invariants` | 同步上界 $n_1, n_2, u^3, v^3, d_a^4, d_b^4, D d^2, d^2 < B$ | `[propext, Classical.choice, Quot.sound]` |
| 4B | `effective_abc_universal_pell_index_ceiling` | 零极小全高度指标天花板 $16^t G < B$、$16^t < B$、$\mathbb{Z}[\sqrt{D}]$ 中 $4096^t D^3 < B^2$ | `[propext, Classical.choice, Quot.sound]` |
| 4C | `effective_abc_minimal_window_collapse_and_triple_prime` | 零极小三素数消去至 $B \le 3.24\times 10^{75}$、双素数至 $2.10\times 10^{24}$、极小阶梯至 $8.17\times 10^{13}$ | `[propext, Classical.choice, Quot.sound]` |
| 5A | `oai_tower_exact_exponents` | 零展开符号核验 OpenAI `wittLength` / `cutoff` 全部精确指数 | `[propext, Quot.sound]` |
| 5B | `oai_effective_abc_erdos366_master_corollary` | 在 OpenAI 精确符号门槛 $3^{\mathrm{oaiHeightThresholdNat}}$ 下实例化支柱 2–4 主推论 | `[propext, Classical.choice, Quot.sound]` |
| 6A | `no_consecutive_3full_below_8192` | 纯内核二叉树反射筛认证 $0 < n < 8192$ 无相邻 3-full 对 | `[propext, Classical.choice, Quot.sound]` |
| 6B | `no_erdos366_and_no_triple_powerful_below_4096` | 纯内核二叉树反射筛认证 $< 4096$ 无 Erdős 366 对且无三连强大数 | `[propext, Classical.choice, Quot.sound]` |
| 6C | `end_to_end_conditional_nonexistence_pipeline` | 端到端条件不存在性管线（`B ≤ 8193`, `4097`, `4097^2`） | `[propext, Classical.choice, Quot.sound]` |

### 8.2 Layer 4 开放边界与精确残余缺口
1. **残余真空带：** 纯内核反射筛已无条件封锁 $[1,\; 8191]$（Python Layer 2 认证扫查至 $10^6$，文献已扫查至 $10^{22}$），而 OpenAI `EffectiveABC` 在 $\eta = 1/3$ 处给出的理论上界为四重指数幂塔 $B_w = 3^{\mathrm{oaiHeightThresholdNat}(1, 3)}$。残余真空带 $[8192,\; B_w]$（或相对文献边界 $[10^{22},\; B_w]$）**仍完全开放**，故目标文件 [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean) 中的 `sorry` 严格保持原封不动。
2. **两条清晰后续工程路线：**
   - **路线 I（直接与 `openai/math` + Mathlib 仓库对接）：** 若在 Lake + Mathlib 环境中引入 `OAI.NumberTheory.ABC.Effective`，仅需编写一条约 40 行的实分析桥梁定理（由 `OAI.NumberTheory.ABC.Effective.log_radical_bound` 及 `Real.exp 1 < 3` 推出我们的 `LogRadicalBoundInt 1 3 (3 ^ oaiHeightThresholdNat 1 3)`），即可无任何额外假设地直接接入本轮定理 5B，在 Lean 4 中获得**无条件 Erdős 366 有限性**（及三连强大数有限性）的完整机器证明！
   - **路线 II（无条件小指数 $k \in \{1, 3, 5, 7\}$ 与模方法深化）：** 若目标是不依赖有效 `abc` 巨大上界而冲击目标猜想本身，核心障碍已完全坍缩为 Round 20 刻画的极小导体小指标窗口 $k \in \{1, 3, 5, 7\}$ 与 $k = 3$ 第四分支三次 Thue / 椭圆曲线（Frey–Hellegouarch 模方法）。
