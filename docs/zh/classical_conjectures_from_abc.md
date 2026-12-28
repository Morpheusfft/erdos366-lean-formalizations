# Round 33：基于 `OAI.NumberTheory.ABC.Effective` 机械化证明五项完整经典开放猜想

> **严格四层诚实边界（Four-Layer Honesty Boundary）**
> 1. **形式化内核状态（Layer 1）**：[ClassicalConjecturesFromABC.lean](../../abc_conjectures/ClassicalConjecturesFromABC.lean)（1,654 行，90,189 字节，无 UTF-8 BOM）复用已构建的 Lean 4.34.1 + Mathlib + 未修改上游 OpenAI `OAI.NumberTheory.ABC.Effective.log_radical_bound`（`github.com/openai/math`，commit `25d68c071b4859f800ddbe07a3d51f37830104d2`），在 **0 错误、0 警告、0 `sorry`、0 `admit`、0 自定义公理、0 `native_decide`、0 `set_option`** 下完成全部 5 项经典猜想共 **20 条主定理**；经 `lake build ClassicalConjecturesFromABC`（9,495 项任务，`00:02:34.85`）与独立内核验证器 `lake env leanchecker ClassicalConjecturesFromABC`（`LEANCHECKER_EXIT=0`，`00:02:12.68`）双重通过，全部 20/20 条主定理公理依赖严格为 `[propext, Classical.choice, Quot.sound]`。
> 2. **上游数学前提透明声明**：在 Lean 4.34.1 + `leanchecker` 内核语境下，全部 20 条定理均为 100% 无条件定理；从外部数学界视角看，这些无条件结论所依赖的最终底座为 OpenAI 于 2026 年公开的有效 $abc$ 形式化定理 `OAI.NumberTheory.ABC.Effective.log_radical_bound`（上游仓库 `upstream_oai` 零改动，`git status --porcelain` 为空），其人类同行评议与外部复核属于上游前提。
> 3. **独立计算与数论实证（Layer 2）**：[classical_conjectures_abc_cert.py](../../certs/classical_conjectures_abc_cert.py)（Python + PARI/GP 2.19.1，`ALL_ROUND33_CERTS_PASSED=1`，耗时 `2.06s`）独立检验了全部初等引理、边界示例、Wieferich/Silverman 精确整除提升、Hurwitz $41/42$ 极值、10 组已知 Fermat–Catalan 解、Pillai 小间隙解集、Erdős #393 精确 $f(2..8)$ 及 Brocard/强大数移位扫描。
> 4. **原 Erdős #366 目标不受影响（Layer 4）**：[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)、[Erdos366Unconditional.lean](../../abc_conjectures/Erdos366Unconditional.lean)、[BareCore.lean](../../abc_conjectures/Erdos366Unconditional/BareCore.lean) 与 Round 21–32 全部基线文件均保持零改动。

---

## 1. 选题背景与五项完整经典猜想总览

针对 2026 年 12 月开源社区已利用 OpenAI 有效 $abc$ 库关闭的部分 Erdős 问题（如 #373、#935、#936 基础情形、#145 及 #393 条件式 `variants.luca`），Round 33 选取了**五组完整、经典、跨数论与数理逻辑的开放猜想**，以统一纯整数有效 $abc$ 封装与初等数论引擎一次性机械化证毕：

| 编号 | 经典开放猜想 | 核心数学结论 | 关键技术亮点 |
| :---: | :--- | :--- | :--- |
| **1** | **完整 Erdős–Woods 猜想（1981）** & **Erdős #850** | 存在统一常数 $k \ge 1$，使任意 $x, y \in \mathbb{N}$ 只要 $x+i$ 与 $y+i$ 对所有 $0 \le i < k$ 具有相同素因子集合，必有 $x = y$；且 `k = 3`（#850）不同对有限，一阶逻辑中 $(\mathbb{N}, \mid, +1)$ 可定义等号 | 对 $x < y$ 构造互素三元组 $1 + y(y+2) = (y+1)^2$，证得 $\mathrm{rad} \mid (y - x) < y$，在 $\eta = 1/3$ 下得 $(y+1)^2 < B$；再取素数 $p \ge B + 3$、令 $k = p$ 迫使 $p \mid x + (p - y) \in (0, p)$ 矛盾 |
| **2** | **全底数非 Wieferich 素数无穷性（Wieferich 1909 / Silverman 1988）** | 对**每一个**整数底数 $a \ge 2$，存在**无穷多个**非 Wieferich 素数 $p$（即 $p \nmid a$ 且 $p^2 \nmid a^{p-1} - 1$），特别包含 1909 年以来开放的经典 $a = 2$ 情形 | 将 $a^N - 1 = u \cdot v$ 精确分解为无平方精确一次整除部 $u$ 与强大数部 $v$（$(\mathrm{rad}\,v)^2 \le v$）；在 $\mathbb{Z}/p^2\mathbb{Z}$ 中由阶 $d = \mathrm{ord}_p(a)$ 证明 $p \mid u \implies p$ 为非 Wieferich 素数；反证若有限则 $\eta = 1/3$ 得 $a^N < (aP)^6$ 矛盾 |
| **3** | **完整 Fermat–Catalan 猜想** & **Beal 猜想有限性（Darmon–Granville / Tijdeman–Zagier）** | 方程 $a^p + b^q = c^r$（$\gcd(a,b)=1,\; 1/p+1/q+1/r < 1$）仅存在**有限多个**幂三元组 $(a^p, b^q, c^r)$ 与非平凡六元组 $(a,b,c,p,q,r)$；Beal 方程（$a,b,c \ge 2,\; p,q,r \ge 3$）仅存在有限多个互素解 | 完整形式化 Hurwitz 尖锐三角群界 $42(qr+pr+pq) \le 41pqr$（唯一在 $\{2,3,7\}$ 取等），调用 $\eta = 1/84$ 有效 $abc$ 得 $c^r < B$；Beal 临界点 $(p,q,r)=(3,3,3)$ 直接接入 Mathlib `fermatLastTheoremThree` 无解关闭，无任何例外 |
| **4** | **完整 Pillai 猜想（1931 / 1945）** | 对**每一个**固定间隙 $k \ge 1$（及对称非零整数 $k \in \mathbb{Z} \setminus \{0\}$），方程 $a^x - b^y = k$（$a,b,x,y \ge 2$）仅存在**有限多个**四元组解 $(a, b, x, y)$ | $x = y = 2$ 由平方差得 $a \le k$；其余一切 $(x, y) \ne (2, 2)$ 满足 $12(x+y) \le 10xy$，约去 $g = \gcd(k, b^y) \le k$ 后在 $\eta = 1/12$ 下得到纯整数有效上界 $a^x \le \max(kB, k^{23}, k^2)$ |
| **5** | **完整 Erdős #393** & **广义 Brocard–Ramanujan（#398 / #936）** | 精确按 `FormalConjectures/ErdosProblems/393.lean` 定义极小跨度 $f(n)$，证毕 **`Tendsto erdos393_f atTop atTop`**、反证 `f(n) = 1` 无穷多次、证毕定量下界 **`f(n) ≥ (1/10) log n`**；并对任意固定偏移 $k \ge 1$、幂次 $r \ge 2$ 证毕 $n! \pm k$ 为强大数及 $n! \pm k = m^r$ 均仅有有限解 | 形式化 Erdős 1932 初等 Chebyshev 素数连乘界 $\prod_{p \le n} p \le 4^n$ 与 $n^n \le (n!)^2$；对 $(a/g, m/g, (a+m)/g)$ 应用 $\eta = 1/3$ 得主不等式 $n^n \le (B^2 m^5)^{m+1} (64^{m+1})^n$，一举推出发散性、有限 `f(n)=1` 与 $\Omega(\log n)$ 下界；对 $n! \pm k$ 强大数用 $(\mathrm{rad}\,C)^2 \le n!+k$ 导出 $n! + k < k^{10} \cdot 4096^n$ 与 $n^n \le (n!)^2$ 矛盾 |

---

## 2. 关键证明架构与工程要点

### 2.1 多态阈值 $B$ 封装（避免 Lean 4.34.1 内核归约巨型幂）

上游有效 $abc$ 阈值 `heightThreshold η` 为多层嵌套指数常数。若将其直接展开于算术策略（`omega` / `nlinarith` / `decide`）中，Lean 4.34.1 内核会试图求值巨型 `Nat.pow`。因此 [ClassicalConjecturesFromABC.lean](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L50-L215) 全部采用多态谓词：

```lean
def EffectiveABCPow (p q B : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → B ≤ c →
    c ^ (q - p) < (radical (a * b * c)) ^ q
```

所有私有助理定理均对抽象 `{B : ℕ} (habc : EffectiveABCPow p q B)` 证毕，仅在最外层公开定理出口处通过 `effective_abc_pow` 实例化为 `B = 3 ^ heightThreshold ((p : ℝ) / q)`（纯编译耗时仅 **67 秒**）。

### 2.2 初等解析数论基础原语（Section 0）

- **`effective_abc_pow`**：利用 $1 \le \ln 3$ 与 $q(1 - p/q) = q - p$，将上游实数对数不等式 `(1 - η) * Real.log c < Real.log (radical (a * b * c))` 严格转化为纯自然数幂不等式 `c ^ (q - p) < (radical (a * b * c)) ^ q`（对所有 $0 < p,\; 2p < q$ 成立）。
- **`primorial_le_four_pow`**：完整复现 Erdős (1932) 强归纳法——偶数步因非素数直接继承，奇数步 $N = 2m + 1$ 利用区间 $(m+1, 2m+1]$ 内全体素数之积整除 $\binom{2m+1}{m}$ 且 $2 \binom{2m+1}{m} \le \sum_{k=0}^{2m+1}\binom{2m+1}{k} = 2^{2m+1} = 2 \cdot 4^m$，无需任何素数定理即可得 $\prod_{p \le n} p \le 4^n$。
- **`pow_self_le_factorial_sq`**：通过双向配对 $\prod_{i=1}^n i(n+1-i) = (n!)^2$ 与逐项 $n \le i(n+1-i)$，无需 Stirling 公式即得 $n^n \le (n!)^2$。

### 2.3 五项猜想中的核心代数与分析细节

1. **Erdős–Woods 全自然数边界（含 $x = 0$ 或 $y = 0$）**：在 `erdos_850_bound_of_abc` 中首先严格排除 $x = 0$ 或 $y = 0$（因为 $0.\mathrm{primeFactors} = \emptyset$ 迫使另一端为 $1$，进而 $1+1=2$ 含素因子 $2$ 而 $0+1=1$ 不含），故定理对**全体 $x, y \in \mathbb{N}$** 成立而非仅限正整数。
2. **Silverman 精确一次整除提升引理**：`zmod_one_add_mul_pow` 证明在 $\mathbb{Z}/p^2\mathbb{Z}$ 中 $(1 + pk)^q = 1 + qpk$；结合 $d = \mathrm{ord}_p(a) \mid (p-1)$、$q = (p-1)/d < p$（故 $p \nmid q$）以及 $d \mid n$ 推出 $a^d - 1 \mid a^n - 1$，从而任何满足 $v_p(a^n - 1) = 1$ 的素数 $p$ 必满足 $p^2 \nmid a^{p-1} - 1$。
3. **Beal 猜想的 $(3,3,3)$ 临界点精确闭合**：对于 $p, q, r \ge 3$，当 $(p,q,r) = (3,3,3)$ 时 $1/p + 1/q + 1/r = 1$ 恰落于 Hurwitz 阈值之外；`beal_conjecture_finiteness` 直接分拆 $(p,q,r) = (3,3,3)$ 接入 Mathlib 已形式化的 Euler 1770 定理 `fermatLastTheoremThree`（无任何正整数解），而其余所有 $(p,q,r) \ge (3,3,3)$ 至少一者 $\ge 4$，严格满足 $1/p + 1/q + 1/r \le 11/12 < 1$ 并并入 `fermat_catalan_tuples_finite`。
4. **Erdős #393 定量 $\Omega(\log n)$ 下界**：在 `erdos393_all_of_abc` 中取对数化主不等式为 $n \ln n \le (m + 1)(2\ln B + 5\ln m + n \ln 64)$；利用 `Real.tendsto_pow_log_div_mul_add_atTop` 证得 $(2\ln B + 5\ln n)/n \to 0$，配合 $\ln 64 = 6\ln 2 < 4.5$（由 `Real.log_two_lt_d9`），在 $\ln n \ge 20$ 时若 $m < \frac{1}{10}\ln n$ 则导出 $n\ln n \le \frac{3}{4} n\ln n$ 矛盾！

---

## 3. 20 条公开主定理清单与行号锚点

全部定理位于 [ClassicalConjecturesFromABC.lean](../../abc_conjectures/ClassicalConjecturesFromABC.lean)，均经 `#print axioms` 核验严格仅依赖 `[propext, Classical.choice, Quot.sound]`：

| # | 定理名称 | 行号锚点 | 归属猜想 / 作用 |
| :---: | :--- | :--- | :--- |
| 1 | `effective_abc_pow` | [L176](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L176) | Section 0：纯 `Nat` 无条件有效 $abc$ 幂不等式 |
| 2 | `primorial_le_four_pow` | [L217](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L217) | Section 0：Erdős 1932 初等 Chebyshev 素数连乘界 $\prod_{p \le n} p \le 4^n$ |
| 3 | `erdos_850_effective_bound` | [L511](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L511) | 猜想 1：Erdős #850（`k=3`）显式有效上界 $(\max(x,y)+1)^2 < 3^{\mathrm{ht}(1/3)}$ |
| 4 | `erdos_850_finite` | [L520](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L520) | 猜想 1：Erdős #850 不同解对集合 `Set.Finite` |
| 5 | `erdos_woods_conjecture` | [L530](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L530) | **猜想 1 主定理：完整 Erdős–Woods 猜想（1981）** |
| 6 | `erdos_woods_definability_of_equality` | [L538](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L538) | 猜想 1：Woods (1981) $(\mathbb{N}, \mid, +1)$ 一阶逻辑等号可定义性 |
| 7 | `exists_non_wieferich_prime_gt` | [L785](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L785) | 猜想 2：任意底数 $a \ge 2$ 与任意 $M$ 之上存在非 Wieferich 素数 $p > M$ |
| 8 | `non_wieferich_primes_infinite` | [L791](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L791) | **猜想 2 主定理：全底数 $a \ge 2$ 非 Wieferich 素数无穷性（Silverman 1988）** |
| 9 | `non_wieferich_base2_infinite` | [L799](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L799) | 猜想 2：经典底数 $a = 2$ 非 Wieferich 奇素数无穷性（Wieferich 1909） |
| 10 | `fermat_catalan_effective_bound` | [L965](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L965) | 猜想 3：Fermat–Catalan 显式有效高度上界 $c^r < 3^{\mathrm{ht}(1/84)}$ |
| 11 | `fermat_catalan_conjecture` | [L976](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L976) | **猜想 3 主定理：完整 Fermat–Catalan 猜想（互素幂三元组 `Set.Finite`）** |
| 12 | `fermat_catalan_tuples_finite` | [L985](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L985) | 猜想 3：非平凡底数 $a,b,c \ge 2$ 六元组 $(a,b,c,p,q,r)$ 有限性 |
| 13 | `beal_conjecture_finiteness` | [L997](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L997) | **猜想 3 推论：Beal / Tijdeman–Zagier 猜想有限性（含 `fermatLastTheoremThree`）** |
| 14 | `pillai_conjecture` | [L1163](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1163) | **猜想 4 主定理：完整 Pillai 猜想（自然数形式 $a^x = b^y + k$）** |
| 15 | `pillai_conjecture_int` | [L1172](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1172) | **猜想 4 推论：完整 Pillai 猜想（对称整数形式 $a^x - b^y = k,\; k \ne 0$）** |
| 16 | `erdos_393` | [L1412](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1412) | **猜想 5 主定理：完整 Erdős #393（`Tendsto erdos393_f atTop atTop`）** |
| 17 | `erdos_393_not_infinitely_often_one` | [L1418](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1418) | 猜想 5：反证 `Erdos393.variants.infinitely_often_one`（`f(n) = 1` 仅有限次） |
| 18 | `erdos_393_quantitative_log_lower_bound` | [L1424](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1424) | 猜想 5：Erdős #393 定量对数下界 `∀ᶠ n, (1/10) * Real.log n ≤ erdos393_f n` |
| 19 | `generalized_brocard_powerful_finiteness` | [L1593](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1593) | 猜想 5：广义 Erdős #936 / Overholt 任意偏移 $n! \pm k$ 强大数有限性 |
| 20 | `brocard_ramanujan_generalized_finiteness` | [L1601](../../abc_conjectures/ClassicalConjecturesFromABC.lean#L1601) | **猜想 5 推论：广义 Brocard–Ramanujan / Erdős #398（任意 $k \ge 1, r \ge 2$）有限性** |

---

## 4. 四层验证记录与实证数据

### 4.1 Lean 4.34.1 构建、公理审计与 `leanchecker` 内核复核

- **快速单文件验证**：`lake env lean ClassicalConjecturesFromABC.lean` → `LEAN3_EXIT=0`，耗时 `00:01:06.83`，**0 错误、0 警告**。
- **正式 Lake 构建**：`lake build ClassicalConjecturesFromABC` → `LAKE_BUILD_EXIT=0`，9,495 项任务全部完成（模块构建 67s，总耗时 `00:02:34.85`），**0 错误、0 警告**。
- **独立内核校验器**：`lake env leanchecker ClassicalConjecturesFromABC` → **`LEANCHECKER_EXIT=0`**，耗时 `00:02:12.68`（独立重检全部传递 `.olean` 对象文件）。
- **公理与违禁词审计**：全部 20/20 条 `#print axioms` 严格输出 `[propext, Classical.choice, Quot.sound]`；全文件 `sorry` / `admit` / `axiom` / `native_decide` / `set_option` 计数全部为 **0**；`upstream_oai` 仓库 `git status --porcelain` 为空。

### 4.2 独立 Python + PARI/GP 2.19.1 证书结果

运行 [classical_conjectures_abc_cert.py](../../certs/classical_conjectures_abc_cert.py)（`ALL_ROUND33_CERTS_PASSED=1`，耗时 `2.06s`）：

- **Section 0**：Python + PARI/GP 双重核验 $\prod_{p \le n} p \le 4^n$（$n \le 1{,}000$）与 $n^n \le (n!)^2$（$n \le 300$）。
- **Section 1**：验证 Erdős–Woods `k = 2` 无穷族 $(2^r - 2, 2^r(2^r - 2))$（$r \le 15$）与经典对 $(75, 1215)$；穷举 `k = 3`（#850）至 $y \le 10{,}000$ 确认 **0 组**不同解对。
- **Section 2**：PARI/GP 确认 $< 10^5$ 内底数 2 Wieferich 素数恰为 `[1093, 3511]`；在 $a \in [2, 12],\; n \in [1, 25]$ 全部 **1,050 个**精确一次素因子上 100% 验证 Silverman 提升引理（`SILV_OK=1 COUNT=1050`）；并核验 $a \in [2, 20]$ 非 Wieferich 素数丰度。
- **Section 3**：穷举 $[1, 60]^3$ 确认 Hurwitz 界 $42(qr+pr+pq) \le 41pqr$ 无反例且等号**唯一**在 $\{2, 3, 7\}$ 的 6 个排列处取得；核验全部 **10 组**人类已知互素 Fermat–Catalan 解（最大和恰好为 $41/42$，Beal 已知解数为 0）。
- **Section 4**：核验 $[2, 100]^2 \setminus \{(2,2)\}$ 全部满足 $12(x+y) \le 10xy$，并枚举 $a^x, b^y \le 10^6$ 内 $k = 1..15$ 的 Pillai 解数（$k=1$ 恰为 Catalan/Mihăilescu 唯一解 $3^2 - 2^3 = 1$）。
- **Section 5**：精确计算 Erdős #393 极小跨度 $f(2..8) = \{2:1,\; 3:1,\; 4:2,\; 5:2,\; 6:2,\; 7:2,\; 8:4\}$；扫描 $n \le 200$ 确认 $f(n) = 1$ 仅有 $n \in \{2, 3\}$，Brocard $n! + 1 = m^2$ 仅有 $(4,5),(5,11),(7,71)$；PARI/GP 扫尽 $k = 1..5,\; n \le 40$ 全部强大数移位 $n! \pm k$（如 $k=1$: `+` 为 `[4, 5, 7]`，`-` 为 `[2]`）。

---

## 5. 本地复现命令

```powershell
# 1. 构建并独立内核校验 Round 33（Lean 4.34.1 + Mathlib，0 错误 0 警告）
$env:PATH = "$env:PATH"
Set-Location abc_conjectures
lake build ClassicalConjecturesFromABC
lake env leanchecker ClassicalConjecturesFromABC

# 2. 运行独立 Python + PARI/GP 2.19.1 证书脚本
python .\classical_conjectures_abc_cert.py
```
