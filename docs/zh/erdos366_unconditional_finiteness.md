# Round 22（路线 A）：直接链接 OpenAI `OAI.NumberTheory.ABC.Effective` 与 Round 21 核心库——Erdős 366（弱/完整变体）、三连强大数及全体连续 $(r, s)$-full 对的无条件 Lean 4.34.1 机器证明

> **严格四层诚实边界声明（Layer 1–4 Honesty Boundary）**
> - **无条件证明的内容（已完全闭合，零额外假设、零自定义公理、零 `sorry`）：** 在独立的 Lake + Mathlib + Lean 4.34.1 项目 [oai_abc_erdos366](../../oai_abc_erdos366) 中，直接从**未作任何修改**的上游仓库 `github.com/openai/math`（commit `25d68c071b4859f800ddbe07a3d51f37830104d2`）全量编译了 `OAI.NumberTheory.ABC.Effective.Main`（全部 568 个传递依赖模块，零第三方非 Mathlib 仓库依赖），并通过实分析与素因数分解桥接模块 [Erdos366Unconditional.lean](../../abc_conjectures/Erdos366Unconditional.lean) 接入 Round 21 核心库 [BareCore.lean](../../abc_conjectures/Erdos366Unconditional/BareCore.lean)，产出 **9 条 100% 无条件公开定理**（Erdős 366 弱变体有限性与有界可判定性、完整 Erdős 366 正反向有限性、三连强大数有限性、全体 $1/r + 1/s < 1$ 连续 $(r, s)$-full 对无条件有限性，以及无条件临界 $A B < B_w^2$ 与全高度 Pell/指标天花板 $16^t < B_w,\; 4096^t D^3 < B_w^2$）。
> - **目标开放猜想状态（Layer 4）：** Erdős Problem 366 弱变体（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean)，是否存在相邻正 3-full 整数对）**本身仍为真正开放问题**，该目标文件（9 行）中的 `sorry` **完全原封不动**。本轮无条件证明的是**解集有限、显式上界 $n + 1 < 3^{\mathrm{oaiHeightThresholdNat}(1, 3)}$ 及存在性严格归约为有限可判定问题**，而非判定 $[8192,\; 3^{\mathrm{oaiHeightThresholdNat}(1, 3)})$ 真空带内是否存在解。
> - **双重内核验证（Lean 4.34.1 + 独立 `leanchecker`）：**
>   1. `lake build OAI.NumberTheory.ABC.Effective.Main`：**`OAI_BUILD_EXIT=0`**（9,493 项 Lake 任务，耗时 **1010.62 s**，16 核本地全量编译）；
>   2. `lake build Erdos366Unconditional`：**`UNCOND_BUILD_EXIT=0`**（[Erdos366Unconditional.lean](../../abc_conjectures/Erdos366Unconditional.lean) 324 行编译 **57 s**，**0 error / 0 warning / 0 `sorryAx`**，全部 **9/9** 公开定理公理依赖严格为标准公理 `[propext, Classical.choice, Quot.sound]` / `[propext]`）；
>   3. 独立内核复检器 `lake env leanchecker Erdos366Unconditional`：**`LEANCHECKER_EXIT=0`**（耗时 **696.62 s**）；
>   4. 上游源码完整性：`git -C upstream_oai status --porcelain` 输出为空（`UPSTREAM_DIRTY_LEN=0`），`HEAD = 25d68c071b4859f800ddbe07a3d51f37830104d2`；Round 21 Bare Lean 4.33.1 独立产物 [EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean)（11,771 行）完全保持原样。

---

## 1. 复现环境与精确依赖锁

| 组件 | 精确版本 / 提交 SHA / 校验值 | 说明 |
| :--- | :--- | :--- |
| **Lean 工具链** | `leanprover/lean4:v4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`) | 官方 Windows 发行包 SHA256 `667394ecf6708a228221eb4919c0bdb419966b7408bcf3089a9096a6f4ae62c9`，安装于 `.\tools\lean-4.34.1-windows` |
| **Mathlib** | `leanprover-community/mathlib4 @ d13f23b723b8a846827a245b89c10fc7d3f11612` | 与上游 `openai/math` `lake-manifest.json` 完全一致（8,908 份预编译 `.olean`） |
| **上游 OpenAI `EffectiveABC`** | `github.com/openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2` | 稀疏检出 5 个子目录（568 个传递模块，0 个第三方非 Mathlib 依赖，**0 行改动**） |
| **工程配置** | [lakefile.toml](../../abc_conjectures/lakefile.toml) + [lean-toolchain](../../abc_conjectures/lean-toolchain) | `autoImplicit = false`，`OAI` 库指向 `upstream_oai/lean`（`globs = ["OAI.+"]`） |
| **Round 21 核心库** | [BareCore.lean](../../abc_conjectures/Erdos366Unconditional/BareCore.lean)（11,751 行） | [EffectiveABCErdos366Finiteness.lean](../../erdos366_bare/EffectiveABCErdos366Finiteness.lean) 逐字复制（仅去掉末尾 20 行 `#print axioms`） |
| **无条件主桥接模块** | [Erdos366Unconditional.lean](../../abc_conjectures/Erdos366Unconditional.lean)（324 行） | 4 条精确桥接引理 + 5 条无条件主定理（全部 `#print axioms` 审计通过） |

---

## 2. 核心桥接证明架构（4 条精确桥梁引理）

### 2.1 `isPrime_iff_natPrime` 与 `oai_radical_eq_bare_rad`
1. **素数定义逐字等价：** Mathlib 的 `Nat.prime_def`（`Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p`）与 Bare Lean `EffectiveABCErdos366Finiteness.IsPrime p` 在定义上完全一致，一步 `rw [Nat.prime_def]; rfl` 即证（仅依赖 `[propext]`）。
2. **根基函数精确相等：** 对任意正整数 $n > 0$，上游 `OAI.NumberTheory.ABC.radical n := n.primeFactors.prod id` 与 Round 21 可计算根基 `EffectiveABCErdos366Finiteness.rad n` 均为正整数。由 `Nat.eq_of_factorization_eq`，对任意素数 $p$ 比较双方 `Nat.factorization`：
   - 左侧由 `Nat.factorization_prod` 与 `Nat.Prime.factorization` 立得 $(\prod_{q \in \mathrm{primeFactors}(n)} q).\mathrm{factorization}\; p = \mathbf{1}_{p \mid n}$；
   - 右侧由 Round 21 定理 1A（`rad_basic_props`）的无平方性 $\neg(p^2 \mid \operatorname{rad}(n))$ 与 $p \mid \operatorname{rad}(n) \iff p \mid n$ 立得 $(\operatorname{rad} n).\mathrm{factorization}\; p = \mathbf{1}_{p \mid n}$。
   从而对一切 $n > 0$ 有 **`OAI.NumberTheory.ABC.radical n = EffectiveABCErdos366Finiteness.rad n`**！

### 2.2 `oai_heightThreshold_eq_bare` 与 `oai_log_radical_bound_int`
1. **符号幂塔精确恒等：** 对任意正整数 $p, q > 0$，由 `Nat.ceil_le` 与 `Nat.ceilDiv_eq_add_pred_div` 证得
   $$\left\lceil \frac{64000}{p / q} \right\rceil_+ = \left\lfloor \frac{64000 q + p - 1}{p} \right\rfloor,$$
   进而在自由变量 $p, q$ 上一步符号化简（零大指数展开！）即证：
   $$\mathrm{OAI.NumberTheory.ABC.Effective.heightThreshold}\!\left(\frac{p}{q}\right) = \mathrm{EffectiveABCErdos366Finiteness.oaiHeightThresholdNat}\; p\; q.$$
2. **无条件纯 `Nat` 有效 `abc`（核心桥梁定理 `oai_log_radical_bound_int`）：** 对任意 $0 < p$、$2 p < q$（即 $\eta = p/q \in (0, 1/2)$）及任意互素正整数 $a + b = c$ 满足 $c \ge 3^{\mathrm{oaiHeightThresholdNat}\, p\, q}$：
   - 由 Mathlib `Real.exp_one_lt_three` 得 $1 \le \log 3$，从而
     $$\mathrm{heightThreshold}(\eta) \le \mathrm{heightThreshold}(\eta)\log 3 = \log\!\bigl(3^{\mathrm{heightThreshold}(\eta)}\bigr) \le \log c；$$
   - 直接调用上游无条件主定理 **`OAI.NumberTheory.ABC.Effective.log_radical_bound`** 得 $(1 - p/q)\log c < \log\operatorname{radical}(abc)$；
   - 两边同乘 $q > 0$ 并利用 `Real.log_pow`、`Real.log_lt_log_iff` 及 `oai_radical_eq_bare_rad` 消去实对数，无条件导出
     $$c^{q - p} < \operatorname{rad}(a b c)^q,$$
     即 **`EffectiveABCErdos366Finiteness.LogRadicalBoundInt p q (3 ^ oaiHeightThresholdNat p q)`**！

### 2.3 Lean 4.34.1 内核零展开多态 `{B}` 包装技巧
Lean 4.34.1 内核在检查闭项 `Nat.pow 3 (oaiHeightThresholdNat 1 3)` 的归约时会触发 32 位无符号指数保护（refuse to evaluate `Nat.pow`）。通过将下游全部推导封装在自由变量多态辅助引理（`weaker_of_log_bound {B}`、`full_of_log_bound {B}`、`triple_of_log_bound {B}`、`general_rs_of_full_bound {B}`、`pell_of_log_bound_pow3 {e}`）中，仅在最外层以精确句法项传入 `oai_log_radical_bound_int`，内核全程通过指针相等完成类型核验，彻底避免大指数展开，57 s 内 0 error / 0 warning 通过！

---

## 3. 全部 9 条无条件公开定理与双重内核公理审计表

| 编号 | 定理名称（`namespace Erdos366Unconditional`） | 无条件结论摘要（零 `EffectiveABC` 前提！） | `#print axioms` 审计结果 |
| :---: | :--- | :--- | :--- |
| 1 | `isPrime_iff_natPrime` | `EffectiveABCErdos366Finiteness.IsPrime p ↔ p.Prime` | `[propext]` |
| 2 | `oai_radical_eq_bare_rad` | $0 < n \implies \mathrm{radical}\; n = \mathrm{rad}\; n$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | `oai_heightThreshold_eq_bare` | $\mathrm{heightThreshold}(p/q) = \mathrm{oaiHeightThresholdNat}\; p\; q$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | `oai_log_radical_bound_int` | $0 < p,\; 2p < q \implies \mathrm{LogRadicalBoundInt}\; p\; q\; (3^{\mathrm{oaiHeightThresholdNat}\, p\, q})$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | **`erdos366_weaker_unconditional_finiteness`** | 相邻正 3-full 整数对满足 $n + 1 < B_w$、**`Set.Finite`**（含标准 Mathlib `Nat.Prime` 形式）与**有界可判定性等价** | `[propext, Classical.choice, Quot.sound]` |
| 6 | **`erdos366_full_unconditional_finiteness`** | 完整 Erdős 366 `(2-full, 3-full)` 与反向 `(3-full, 2-full)` 皆 $n + 1 < B_f$、**`Set.Finite`** 与有界可判定性 | `[propext, Classical.choice, Quot.sound]` |
| 7 | **`three_consecutive_powerful_unconditional_finiteness`** | 三连强大数皆 $(m + 1)^2 < B_t$ 且解集 **`Set.Finite`** | `[propext, Classical.choice, Quot.sound]` |
| 8 | **`general_rs_full_unconditional_finiteness`** | 对**一切** $r, s \ge 2,\; r + s < r s$（无上界限制！）：连续 $(r, s)$-full 对皆 $n + 1 < B_f$ 且 **`Set.Finite`** | `[propext, Classical.choice, Quot.sound]` |
| 9 | **`erdos366_weaker_unconditional_pell_and_index_bounds`** | 无条件 $W.A \cdot W.B < B_w^2$、$(a'b')(d_a d_b)^2 < B_w$、$16^t < B_w$（一切奇次 $k \ge 5$，零极小性）及极大整环 $4096^t (a'b')^3 < B_w^2$ | `[propext, Classical.choice, Quot.sound]` |

（其中 $B_w := 3^{\mathrm{oaiHeightThresholdNat}(1, 3)}$、$B_f := 3^{\mathrm{oaiHeightThresholdNat}(1, 6)}$、$B_t := 3^{\mathrm{oaiHeightThresholdNat}(1, 4)}$。）

---

## 4. 精确剩余开放边界（Layer 4）

- **已彻底闭合：** 相邻 3-full、完整 Erdős 366、三连强大数及一切 $1/r + 1/s < 1$ 连续 $(r, s)$-full 对的**无条件显式有限性与有界可判定性**已在 Lean 4.34.1 内核与独立 `leanchecker` 中 100% 机器验证通过。
- **仍开放的问题：** [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean) 所问的存在性（以及对应的“不存在任何解”）受限于四重指数门槛 $B_w = 3^{\mathrm{oaiHeightThresholdNat}(1, 3)}$ 与当前扫描下界（纯内核 $8192$ / 文献 $10^{22}$）之间的巨大真空带，仍无法通过直接枚举闭合；若要继续向原始存在/不存在性推进，需转向路线 B（针对 Round 20 刻画的极小导体小指标窗口 $k \in \{1, 3, 5, 7\}$ 与 $k = 3$ 第四分支三次 Thue / Frey 曲线模方法）。
