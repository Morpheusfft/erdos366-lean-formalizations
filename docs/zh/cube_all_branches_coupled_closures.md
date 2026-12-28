# Round 30（路线 A）：`k = 3` 全分支耦合丢番图闭合、无穷 Thue–Mahler 族、模 24 二次互反律与三态大总定理（零极小性、零 Mathlib）

> **严格四层诚实边界（Four-Layer Honesty Boundary）**
> - **目标开放猜想（Layer 4）**：[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)（是否存在正整数 $n > 0$ 使 $n$ 与 $n + 1$ 同为 3-full）**始终原封未动、含 `sorry`、数学上仍为开放问题**。
> - **仍未闭合的真正开放区域**：全局高于 $10^{12}$、`k = 3` 通用非平方态（Regime III）高于 $16 \times 10^{36}$、`k = 3` 平方-$P$ 态（Regime I：$4V'+1 = x^2$，含第四分支）高于 $16 \times 10^{72}$、以及 `k = 3` 三倍平方-$Q$ 态（Regime II：$4V'+3 = 3z^2$）高于 $432 \times 10^{72}$ 的相邻 3-full 解是否存在，均仍为**真正开放问题**。
> - **本轮 100% 机器核验成果**：在**零极小性 `hmin`、零 `Squarefree a'/b'`、零 Mathlib、仅 `import Lean`** 的裸 Lean 4.33.1 单文件 [CubeAllBranchesCoupledClosures.lean](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean)（19,362 行，1,177,061 字节，102 条纯内核 `by decide` 证书）中，全量冷编译 **`R30_STANDALONE_EXIT=0`**（耗时 `00:07:19.30`，**0 错误，0 警告**），全部 **16 条**公开定理公理依赖严格为 `[propext, Classical.choice, Quot.sound]`；独立 Python 3 + PARI/GP 2.19.1 证书 [cube_all_branches_coupled_closures_cert.py](../../certs/cube_all_branches_coupled_closures_cert.py) 全量绿灯（`ALL_ROUND30_CERTS_PASSED=1`，`PARI_R30_ALL_OK=1`）。

---

## 1. 本轮核心突破总览

Round 29 将 `k = 3` 全四分支统一推进到 $\min(n_1, n_2) > 16 \times 10^{36}$ 并在极小反例下闭合分支 1a。Round 30 在此基础上沿**路线 A** 对 `k = 3` 全部四个分支（1a、1b、2、3 与包含在平方-$P$ 态内的分支 4）展开系统耦合丢番图闭合，建立六大经典丢番图/互反引擎，最终收束为一统全部 $3 \mid k$ 见证的**无条件三态大总定理**（`round30_cube_all_branches_master_trichotomy`）：

1. **第四分支及一切 `4V'+1 = x²` 态（Regime I）跃升 $10^{18}$ 倍至 $16 \times 10^{72}$**：借助 Round 29 的 $10^{12}$ 证书零新增开销导出离-3 相邻 3-full 桥接定理 `adjacent_threefull_away3_le_1e12_cases`，对**一切**满足 $4V'+1 = x^2$ 的 `k = 3` 见证（涵盖**第四分支**及**分支 1b 平方孪生态**，**零 `hmin`**）证明：
   $$V' = w(w+1),\qquad w > 10^{12},\qquad V' > 10^{24},\qquad \min(n_1, n_2) > 16 \times 10^{72}$$
   较 Round 25 第四分支的 $w \ge 10^9$ 提升 $10^3$ 倍、高度下界较 $1.6 \times 10^{55}$ 跃升 **$10^{18}$ 倍**，并直接击穿显式 ABC 乘数 $K_{1/4} \le 1{,}587{,}401{,}051{,}968$ 与 $K_{1/5} \le 437{,}344{,}829{,}577{,}311$，同时由 Fermat–Euler $X^2+2=y^3$ 排除 $4V'+3 = y^3$。
2. **新发现对称高高度态 `4V'+3 = 3z²`（Regime II）跃升至 $432 \times 10^{72}$ 并建立模 24 互反律**：对一切满足 $4V'+3 = 3z^2$ 的 `k = 3` 见证（**零 `hmin`**）证明：
   $$3 \mid V',\qquad V' = 3u(u+1),\qquad u > 10^{12},\qquad V' > 3 \times 10^{24},\qquad \min(n_1, n_2) > 432 \times 10^{72}$$
   直接击穿显式 ABC 乘数 $K_{1/4} \le 2{,}749{,}459{,}273{,}997$ 与 $K_{1/5} \le 845{,}467{,}171{,}982{,}599$；利用 Euler FLT $n=3$（$u^3 + y^3 = (u+1)^3$）彻底排除 $V'+1 = 3u^2+3u+1 = y^3$ 且强制其全部素因子满足 $p \equiv 1 \pmod 6$ 并存在 $p^4 \mid \max(n_1, n_2)$；利用裸 Lean 4 证明的二次互反律对 $6$ 强制 $4V'+1 = 3z^2 - 2$ 的**每一个素因子**满足 **$p \bmod 24 \in \{1, 5, 19, 23\}$**；且当 $V' \equiv 6 \pmod 9$（即 $u \equiv 1 \pmod 3$）时 $u, u+1$ 均为 3-full，在极小反例 `hmin` 下 **100% 闭合**！
3. **分支 1b 完整二分法、镜像孪生态与模 9 双导体升级至 $77 \le d_a d_b$**：对分支 1b（$V' \equiv 2 \pmod 3$，零 `hmin`），精确二分 $4V'+1$ 是否为完全平方：
   - **平方态（第四分支的镜像孪生）**：$V' = w(w+1),\, w \equiv 1 \pmod 3$，$w, w+1$ 均为 3-full，不仅无条件满足 $\min(n_1, n_2) > 16 \times 10^{72}$、$4V'+3 \ne y^3$、$(w^2+w+1)/3 \ne z^3$，而且在 `hmin` 下 **100% 闭合**！
   - **非平方态**：无条件强制双侧 6 次幂与双导体 $p_P^6 \mid \max,\, p_Q^6 \mid \min,\, d_a, d_b \ge 5,\, d_a d_b \ge 35$；当 $V' \equiv 5, 8 \pmod 9$ 时进一步升级为 **$d_a, d_b \ge 7$ 且 $d_a d_b \ge 77$**！
4. **无穷多素数 Thue–Mahler 族与 Mordell/Euler 经典丢番图耦合全闭合**：对**任意**满足 $3 \mid A$ 且不含 $p \equiv 1 \pmod 6$ 素因子的正整数 $A$（涵盖无穷多素数乘积 $2^s 3^r 5^a 11^b 17^c 23^d \cdots$，$r \ge 1$），完整证明 $w^3 = Az^3 + 1$（$z \ge 1$）无解且 $Az^3 = w^3 + 1$（$z \ge 1$）仅有唯一解 $(A, z, w) = (9, 1, 2)$，一举扫清分支 1b、2、3 中全部 $V' = Az^3$ / $V'+1 = Az^3$ 与立方体的耦合，并配合 Mordell $X^2+3 \ne y^3$、全整数 $3X^2+1 = y^3$ 与 Lebesgue 1850 扫清全四分支上的平方/立方交叉耦合。
5. **通用非平方态（Regime III）强制双侧 6 次幂与双导体下界 + 极小反例三族联合闭合**：只要既不在 Regime I 也不在 Regime II，则对**全部 $3 \mid k$ 见证（零 `hmin`）**无条件存在不同奇素数 $p_a, p_b \ge 5$ 满足 $p_a^6 \mid W.n_1,\; p_a \mid d_a,\; p_b^6 \mid W.n_2,\; p_b \mid d_b$（故 $d_a, d_b \ge 5,\; d_a d_b \ge 35$）；且在任何极小反例 `hmin` 下，**三个子族**（$V' \equiv 1 \pmod 3$、$V' \equiv 2 \pmod 3 \land 4V'+1 = x^2$、$V' \equiv 6 \pmod 9 \land 4V'+3 = 3z^2$）全部 **100% 闭合**！

---

## 2. 全部 16 条公开定理索引与公理审计（Bare Lean 4.33.1）

所有定理均位于独立单文件 [CubeAllBranchesCoupledClosures.lean](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean)（命名空间 `CubeAllBranchesCoupledClosures`，仅 `import Lean`）：

| 编号 | 定理名称 | 行号锚点 | 核心数学内容 | 公理依赖 |
| :---: | :--- | :--- | :--- | :--- |
| 1 | `euler_flt3_int` | [L15191](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L15191) | Euler 1770 FLT $n=3$：$x^3 + y^3 = z^3 \implies xyz = 0$（承自 R29） | 标准三公理 |
| 2 | `global_adjacent_threefull_gt_1e12` | [L16869](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L16869) | 全局相邻 3-full $n > 10^{12}$（承自 R29，102 条内核证书） | 标准三公理 |
| 3 | `cube_all_four_branches_unconditional_gt_16e36` | [L17141](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17141) | 零 `hmin` 下 `k = 3` 全四分支 $V' > 10^{12},\, \min > 16 \times 10^{36}$（承自 R29） | 标准三公理 |
| 4 | `adjacent_threefull_away3_le_1e12_cases` | [L17202](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17202) | **（新）**离-3 相邻 3-full $\le 10^{12}$ 仅 6 解 $\{7, 8, 15, 63, 80, 2400\}$（零新证书） | 标准三公理 |
| 5 | `mordell_sq_add_three_ne_cube` | [L17344](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17344) | **（新）**经典 Mordell 方程：$\forall X, y \in \mathbb{Z},\; X^2 + 3 \ne y^3$ | 标准三公理 |
| 6 | `three_sq_add_one_eq_cube_int` | [L17457](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17457) | **（新）**全整数（偶奇全覆）：$3X^2 + 1 = y^3 \iff X = 0 \land y = 1$ | 标准三公理 |
| 7 | `centered_hex_eq_cube_int` | [L17600](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17600) | **（新）**中心六边形数非立方：$3u^2 + 3u + 1 = y^3 \iff u \in \{0,-1\} \land y = 1$ | 标准三公理 |
| 8 | `three_sq_add_one_eq_four_cube_int` | [L17633](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17633) | **（新）**$3z^2 + 1 = 4y^3 \iff z \in \{\pm 1\} \land y = 1$ | 标准三公理 |
| 9 | `thue_mahler_no_one_mod_six_cube_pm_one` | [L17739](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L17739) | **（新）**无穷多素数 Thue–Mahler 闭合：$w^3 \pm Az^3 = 1$（$\forall 3\mid A$ 自由 $1\bmod 6$ 素数） | 标准三公理 |
| 10 | `prime_dvd_three_sq_sub_two_mod_24` | [L18010](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L18010) | **（新）**对 $6$ 的二次互反律：$p \mid 3z^2 - 2 \implies p = 2 \lor p \bmod 24 \in \{1, 5, 19, 23\}$ | 标准三公理 |
| 11 | `cube_branch1a_dual_sixth_power_and_couplings` | [L18387](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L18387) | **（新）**分支 1a 零 `hmin` 双侧 6 次幂（$p_P \equiv 5 \bmod 6,\, p_Q \equiv 3 \bmod 4,\, d_a d_b \ge 35$）与平方/立方耦合 | 标准三公理 |
| 12 | `cube_branch1b_complete_dichotomy_and_couplings` | [L18491](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L18491) | **（新）**分支 1b 完整二分（镜像孪生态 $> 16\times 10^{72}$ 且 `hmin` 闭合；非平方态 $35/77 \le d_a d_b$）与 Thue–Mahler 耦合 | 标准三公理 |
| 13 | `cube_square_P_all_branches_gt_16e72` | [L18762](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L18762) | **（新）**Regime I（$4V'+1 = x^2$，含第四分支）：$w > 10^{12},\, \min > 16\times 10^{72}$，击穿 $K_4 \le 1.587\times 10^{12},\, K_5 \le 4.373\times 10^{14}$ | 标准三公理 |
| 14 | `cube_three_square_Q_unconditional_gt_432e72` | [L18866](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L18866) | **（新）**Regime II（$4V'+3 = 3z^2$）：$u > 10^{12},\, \min > 432\times 10^{72}$，击穿 $K_4 \le 2.749\times 10^{12},\, K_5 \le 8.454\times 10^{14}$，FLT3 + 模 24 律 + $V'\equiv 6\pmod 9$ 极小闭合 | 标准三公理 |
| 15 | `cube_branches23_complete_couplings` | [L19039](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L19039) | **（新）**分支 2/3 纯算术 Thue–Mahler 与 $V'=u^2,\, V'=3u^2,\, V'+1=u^2$ 全耦合闭合 | 标准三公理 |
| 16 | `round30_cube_all_branches_master_trichotomy` | [L19164](../../erdos366_bare/CubeAllBranchesCoupledClosures.lean#L19164) | **（新）**Round 30 `k = 3` 全分支无条件三态大总定理（Regime I/II/III 完备覆盖 + 极小反例三族联合闭合） | 标准三公理 |

---

## 3. 关键证明技术亮点

- **零理想、零 Mathlib 的 $\mathbb{Z}[\omega]$ 唯一分解闭合**：
  - `mordell_sq_add_three_ne_cube`：奇 $X$ 由 $y^3 \equiv 4 \pmod 8$ 瞬间排除；偶 $X = 2u$ 构造 $\alpha = (2u+1) + 2\omega \in \mathbb{Z}[\omega]$，其范数 $N(\alpha) = 4u^2 + 3 = y^3$ 且 $N(\alpha - \bar{\alpha}) = 12$，由 $\gcd(y, 6) = 1$ 得 $\alpha$ 与 $\bar{\alpha}$ 互素，从而 $\alpha = u_0 \gamma^3$。利用 $\gamma^3 = A + B\omega$ 中 $3 \mid B$、$2 \mid B$ 及 $A$ 奇的模 2/模 3 奇偶性一次性毙掉全部 6 个单位 $u_0 \in \{\pm 1, \pm \omega, \pm \omega^2\}$！
  - `three_sq_add_one_eq_cube_int`：奇 $X$ 同由 $y^3 \equiv 4 \pmod 8$ 排除；偶 $X = 2u$ 构造 $\alpha = (1 + 2u) + 4u\omega$，$N(\alpha) = 12u^2 + 1 = y^3$，$N(\alpha + \bar{\alpha}) = 4$，由 $y$ 奇得 $\alpha = u_0 \gamma^3$。$u_0 \in \{\pm \omega, \pm \omega^2\}$ 由 $A$ 奇/$B$ 偶立即淘汰；$u_0 = \pm 1$ 导出 $2A - B = (2a-b)(a+b)(a-2b) = \pm 2$，穷举 $|a|, |b| \le 1$ 立即强制 $B = 0 \implies u = 0 \implies X = 0,\, y = 1$！
- **20 行裸 Lean 4 证明对 $6$ 的二次互反律**：利用 `quadInt_freshman_dream (-3)` 计算 $(1 + \sqrt{-3})^p \equiv 1 + (-3)^{(p-1)/2}\sqrt{-3} \pmod p$，配合 $(1+\sqrt{-3})^6 = 64$ 与 Fermat 小定理 $2^{p-1} \equiv 1 \pmod p$ 直接导出欧拉判别式 $(-3)^{(p-1)/2} \equiv (\frac{-3}{p}) \pmod p$，再与已形式化的 `gauss_lemma_neg_two` 相乘即得 $6^{(p-1)/2} \equiv (\frac{-3}{p})(\frac{-2}{p}) \pmod p$，严格证明 $p \mid 3z^2 - 2 \implies p = 2 \lor p \bmod 24 \in \{1, 5, 19, 23\}$。
- **零新增内核证书的 $10^{18}\times$ 高度跃升**：Round 29 的 102 条纯内核 `check357` 证书已经验证了全部 $\le 10^{12}$ 的 3-full 整数的离-$\{3,5,7\}$ 邻居。`adjacent_threefull_away3_le_1e12_cases` 直接复用这套已验证证书（零新增 `by decide` 计算），对任意满足 $M \bmod 8 \in \{0, 7\}$ 且离-3 双侧 3-full 的 $M \le 10^{12}$ 证明 $M \in \{7, 8, 15, 63, 80, 2400\}$，从而在 Regime I（$V' = w(w+1)$）与 Regime II（$V' = 3u(u+1)$）同时实现 $w, u > 10^{12}$、$\min(n_1, n_2) > 16 \times 10^{72}$ 与 $432 \times 10^{72}$！

---

## 4. 四层验证与独立复现命令

```powershell
# 1. Layer 1: 裸 Lean 4.33.1 全量冷编译（import Lean ONLY，0 错误，0 警告，16/16 标准公理）
$env:LEAN_PATH = ''
& lean .\CubeAllBranchesCoupledClosures.lean

# 2. Layer 2: 独立 Python 3 + PARI/GP 2.19.1 椭圆曲线与 16 组 Thue–Mahler 方程核验
python .\cube_all_branches_coupled_closures_cert.py
```

- **冷编译实测**：`R30_STANDALONE_EXIT=0`，`ELAPSED=00:07:19.30`，19,362 行 / 1,177,061 字节，0 错误，0 警告，16/16 条公开定理均严格依赖 `[propext, Classical.choice, Quot.sound]`。
- **独立证书实测**：`ALL_ROUND30_CERTS_PASSED=1`（`PARI_R30_THUE_CHECKED=16`，`PARI_R30_ALL_OK=1`，耗时 `0.04s`），在 PARI/GP 2.19.1 中独立核验椭圆曲线 $E(-3), E(-2), E(-27), E(-432)$ 的有理秩与挠点、模 24 互反律、16 组 Thue–Mahler 方程及全部 ABC 精确整数门槛。
