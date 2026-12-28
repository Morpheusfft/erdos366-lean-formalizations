# Round 31：`k = 1` 小核窗口 $a_0', b_0' \in \{17, 19, 21, 22, 23\}$ 的首个类数 3 无理想引擎、$h \in \{1, 2, 3, 4\}$ 立方互反律与残余核 $a_0' b_0' \ge 754$

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 31）在**零极小性假设 `hmin`、零 `Squarefree a'/b'`、零 Mathlib** 下，一次性攻克 `k = 1` 规范无平方 Pell 核的接下来**五个**最小窗口 **$a_0', b_0' \in \{17, 19, 21, 22, 23\}$**（$17X^2 \pm 1$、$19X^2 \pm 1$、$21X^2 \pm 1$、$22X^2 \pm 1$、$23X^2 \pm 1$）：
>   1. 将纯内核非 3-full 判定引擎推进至 **$23 \times 10^{16} + 1$**（138 个已证素数 $2\text{--}787$，$797^6 > 23 \times 10^{16} + 1$）；
>   2. 统一构建非 UFD 类数 4（$\mathbb{Z}[\sqrt{-17}] \cong C_4$、$\mathbb{Z}[\sqrt{-21}] \cong C_2 \times C_2$）与类数 2（$\mathbb{Z}[\sqrt{-22}] \cong C_2$）无理想下降、纯立方全排除与模 9 / 模 $p$ 三次互反引擎（共 **42 组**全域湮灭，含 $\mathbb{Z}[\sqrt{-21}]/9$ 仅占 **2/54 单位立方类** $\pm 1 \pmod 9$ 及 $22X^2+1$ **偶奇全 $X \in \mathbb{Z}$** 全覆）；
>   3. 构建 Heegner UFD 引擎 $\mathbb{Z}[\frac{1+\sqrt{-19}}{2}]$（$h = 1$，纯立方偶奇全 $X$ 排除 + **24 组**全域湮灭）以及本项目**首个类数 3（$3 \mid h$）纯整数无理想引擎** $\mathbb{Z}[\frac{1+\sqrt{-23}}{2}]$（$h = 3,\; \mathrm{Cl} \cong C_3$），无需任何 Dedekind 理想即证毕万能立方商定理 `wc_c6_prim_div_cube` 并借助线性二分非表示验证器无条件湮灭 **30 组**无穷族（含奇 $X$ 下 $23X^2+1 \ne y^3, 16y^3$、16 组偶 $X$ 非主素数族与 12 组奇 $X$ 主素数族），五窗口全高度湮灭总数达 **96 组**；
>   4. 以 4 套多态纯内核检查器与 **170 条**默认心跳安全 `by decide` 证书穷举全部五个窗口 $X \le 10^8$ 的 **31,718 个唯一 $X$ / 49,051 个模 8 存活候选**（零命中），无条件将五个窗口推至 **$17/19/21/22/23 \times 10^{16} < n$**，并将剩余一般 `k = 1` 规范无平方 Pell 核无条件推高至 **$26 \le a_0',\; 26 \le b_0',\; 754 \le a_0' b_0'$**（自动跳过非无平方的 $24, 25, 27, 28$，最小剩余互素无平方对为 $(26, 29)$）。
> - 五个窗口各自高于 $17\text{--}23 \times 10^{16}$ 的高高度区域以及一般核 $a_0', b_0' \ge 26,\; a_0' b_0' \ge 754$ **仍然开放**。Round 21–30 既有基线文件及 `oai_abc_erdos366/upstream_oai/` **零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [SmallCoreLe23Obstructions.lean](../../erdos366_bare/SmallCoreLe23Obstructions.lean) | 20,716 行独立单文件（1,253,327 字节，912 条声明），`import Lean` ONLY，零 Mathlib、零 `Real`/`Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、**188 条**本轮纯内核 `by decide` 证书（18 条素数覆盖 / 模 9 / 立方互反 / 类数 3 非表示证书 + 170 条高度穷举证书，全部在默认心跳内）；清空 `LEAN_PATH` 全量冷编译 **`R31_STANDALONE_EXIT=0`**（耗时 `00:09:09.82`，**0 错误，0 警告**），全部 **28 条**公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [small_core_le23_obstructions_cert.py](../../certs/small_core_le23_obstructions_cert.py) | 独立证书全绿（`PARI_R31_ALL_OK=1`, `IDEAL_FREE_IDENTITIES_OK=1`, `LOCAL_ANNIHILATIONS_OK=96 (17:12, 19:24, 21:13, 22:17, 23:30)`, `EXHAUSTION_1E8_OK=1 (unique_X=31718, mod8_cands=49051, hits=0)`, `ABC_AND_RESIDUAL_CORE_OK=1 (min_core=26, min_prod=754)`, `ALL_ROUND31_CERTS_PASSED=1`，耗时 `0.19s`），含 PARI/GP 2.19.1 `bnfinit` 类群结构核验 |
| **Layer 3 (中文数学与形式化报告)** | [small_core_le23_obstructions.md](./small_core_le23_obstructions.md) | 本文件，完整记录 5 个核心数学与形式化突破、28 条主定理行号索引与剩余真正瓶颈 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留；Round 21–30 独立基线与 `oai_abc_erdos366/upstream_oai/` 零改动 |

---

## 2. 本轮五大数学与形式化突破（全部纯整数形式化，零 `hmin`）

### 突破一：单引擎纯内核非 3-full 判定直达 $23 \times 10^{16} + 1$（138 个已证素数）
- **Lean 定理**：[`not3FullLe23e16_sound`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L14677)
- **原理与验证**：在既有 `primesPart1`（$2\text{--}269$）与 `primesPart2`（$271\text{--}619$）后追加 24 个素数 `primesPart2c = [631..787]`，经纯内核证书 `cert_covers_part2c` 证毕区间 $[631, 796]$ 完整覆盖（共 **138 个**已证素数）。因 $797^6 = 256{,}300{,}780{,}296{,}434{,}329 > 23 \times 10^{16} + 1$，剥离 138 个素数后的任意 3-full 余数必退化为 $q^3, q^4, q^5$（$q \ge 797$），配合深度-10 二分逆元器 `findInvMod`（支持全部素数 $p < 1024$），单引擎覆盖全部五个窗口直达 $X = 10^8$。

### 突破二：统一非 UFD 类数 4（$C_4$ 与 $C_2 \times C_2$）及类数 2 引擎——$\mathbb{Z}[\sqrt{-17}], \mathbb{Z}[\sqrt{-21}], \mathbb{Z}[\sqrt{-22}]$
- **Lean 定理**：
  - [`seventeen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15821)（**全部正整数 $X \ge 1$，偶奇全覆**！奇 $X$ 满足 $17X^2+1 \equiv 2 \pmod 4 \ne y^3$）
  - [`twentyone_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15837)（**全部正整数 $X \ge 1$，偶奇全覆**！奇 $X$ 满足 $21X^2+1 \equiv 2 \pmod 4 \ne y^3$）
  - [`twentytwo_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15853)（**全部正整数 $X \ge 1$，偶奇全覆**！$22X^2+1$ 恒奇，直接入 $\mathbb{Z}[\sqrt{-22}]$ 下降）
  - [`z17_cube_mod9_all`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16004)（$\mathbb{Z}[\sqrt{-17}]/9$ **全域 81 元**立方律——仅占 **9 个类**，覆盖 $3 \mid N(\gamma)$！）
  - [`z21_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16017)（$(\mathbb{Z}[\sqrt{-21}]/9)^\times$ **超强压缩律**——54 个单位的立方仅落入 **2 个类** $\pm 1 \pmod 9$！）
  - [`z22_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16031)（$(\mathbb{Z}[\sqrt{-22}]/9)^\times$：8/72 立方类）
  - [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16311)（统一 $d \in \{17, 21, 22\}$ 模 9 + 模 $p$ 三次互反总判据）
  - [`seventeen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16536)（6 组 $p y^3$ + 6 组 $p^2 y^3$ = **12 组**）
  - [`twentyone_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16574)（7 组 $p y^3$ + 6 组 $p^2 y^3$ = **13 组**）
  - [`twentytwo_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16613)（10 组 $p y^3$ + 7 组 $p^2 y^3$ = **17 组，偶奇全 $X \in \mathbb{Z}$ 成立**！）
- **纯整数 $h \in \{2, 4\}$ 关键机制**：
  - 统一约化下降 `zd_h24_descent` 仅需基础情况 $m \le 5$（$m \ge 6 \implies m^2/4 + 22 < m^2$ 严格下降），导出 $N(\pi) \in \{p, 2p, 3p, 5p\}$；
  - 对 $d = 17$（$C_4$）的 $k = 3$ 支以 `z17_div9_step` 证 $3 \mid a + sb \implies 9 \mid (1 + s\sqrt{-17})(a + b\sqrt{-17})^2$（$p=3$ 显式取 $8 \pm \sqrt{-17}$，$N = 81$）；
  - 对 $d = 21$（$C_2 \times C_2$）的 $k = 3$ 支因 $3 \mid a \implies 3 \mid (a+b\sqrt{-21})^2$ 直接降范，$k = 5$ 支以 `z21_div25_step` 证 $5 \mid a + 2sb \implies 25 \mid (2 + s\sqrt{-21})(a + b\sqrt{-21})^2$（$p = 5$ 显式取 $-17 \pm 4\sqrt{-21}$，$N = 625$）；
  - 对 $d = 22$（$C_2$），$m = 3, 4, 5$ 与 $p = 3, 5$ 均模同余空真，直接给出全部 17 组**偶奇全整数 $X$** 的无条件湮灭。
- **三环模 $p$ 全域湮灭素数列表（合计 42 组）**：
  - **$17X^2 + 1$（偶 $X$）**：$p y^3$ 禁止 $\{157, 293, 349, 353, 409, 509\}$；$p^2 y^3$ 禁止 $\{149, 281, 349, 461, 569, 613\}$；
  - **$21X^2 + 1$（偶 $X$）**：$p y^3$ 禁止 $\{37, 109, 193, 277, 421, 457, 541\}$；$p^2 y^3$ 禁止 $\{37, 109, 193, 337, 373, 541\}$；
  - **$22X^2 + 1$（全部 $X \in \mathbb{Z}$）**：$p y^3$ 禁止 $\{31, 47, 97, 103, 113, 137, 191, 223, 257, 313\}$；$p^2 y^3$ 禁止 $\{23, 31, 103, 199, 223, 311, 313\}$。

### 突破三：Heegner UFD $\mathbb{Z}[\frac{1+\sqrt{-19}}{2}]$（$h = 1$）与本项目首个类数 3 无理想引擎 $\mathbb{Z}[\frac{1+\sqrt{-23}}{2}]$（$h = 3,\; C_3$）
- **Heegner UFD $d = 19$（$c = 5,\; h = 1$）Lean 定理**：
  - [`nineteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17032)（**全部正整数 $X \ge 1$，偶奇全覆**！偶 $X$ 经 Heegner UFD `wc_c5_prim_cube_norm_is_cube`，奇 $X$ 满足 $19X^2+1 \equiv 4 \pmod 8 \ne y^3$）
  - [`w19_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17172)（$(\mathbb{Z}[\omega_{19}]/9)^\times$：8/72 立方类，且因 $19X^2+1 \equiv X^2+1 \not\equiv 0 \pmod 3$ 恒自动满足 $3 \nmid N(\gamma)$！）
  - [`wc19_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17427) 与 [`nineteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17651)：14 组 $p y^3$（$\{5, 7, 11, 43, 47, 61, 73, 101, 137, 139, 157, 163, 191, 199\}$，含小素数 **$5, 7, 11$**！）+ 10 组 $p^2 y^3$（$\{23, 61, 83, 131, 139, 149, 157, 199, 229, 239\}$）= **24 组**全高度湮灭！
- **首个类数 3（$3 \mid h$）引擎 $d = 23$（$c = 6,\; h = 3,\; \mathrm{Cl} \cong C_3$）Lean 定理**：
  - [`wc_c6_prim_div_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17960)（**类数 3 万能立方商定理**）：当 $3 \mid h$ 时常规的「本原立方范数必为元素立方」完全失效（$23X^2 + 1 = y^3$ 本身允许非主理想立方分解，例如 $X=2$ 时 $93 = 3\cdot 31$ 虽非立方，但模 9 立方分解已不唯一）。我们反其道而行之：利用 $\mathrm{Cl}(\mathbb{Q}(\sqrt{-23})) \cong C_3$ 中**任意理想的三次幂 $\mathfrak{I}^3$ 皆主**这一类群结构，零理想构造出纯整数立方因子提升 `wc_c6_h3_descent`（$N(\gamma) \in \{m, 3m\}$）+ `w23_div27_step`（$3 \mid a \implies 27 \mid (1+2\omega)\pi^3$，$3 \mid a+b \implies 27 \mid (-3+2\omega)\pi^3$）+ `wc_c6_single_prime_cube`（含 $p = 2, 3$ 显式生成元）+ `wc_c6_build_cube`（无需互素性追踪！），直接证毕：
    > **对任意本原 $\alpha \in \mathbb{Z}[\frac{1+\sqrt{-23}}{2}]$ 与任意正整数 $M, y \ge 1$（无论偶奇、无论是否含 3 因子），只要 $N(\alpha) = M \cdot y^3$，必存在本原元素 $\eta \in \mathbb{Z}[\frac{1+\sqrt{-23}}{2}]$ 使 $N(\eta) = M$！**
  - 配合结构递归线性二分非表示核验器 `checkWC6NoPrimRep`（`bsearchSq` 作为不可信见证，零 `Nat.sqrt` 阻塞，毫秒级通过 `by decide`），证毕 [`twentythree_times_square_add_one_class3_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L18303) 一举湮灭 **30 组无穷族**：
    1. **奇 $X$ 二进基态（2 组）**：取本原元素 $\alpha = \langle -(X-1)/2,\; X \rangle$（$N(\alpha) = (23X^2+1)/4$），无条件证毕 **$\forall \text{奇 } X \in \mathbb{Z},\; 23X^2 + 1 \ne y^3$**（$M = 2$ 非本原表示）与 **$23X^2 + 1 \ne 16 y^3$**（$M = 4$ 非本原表示），同时关闭 $v_2 \equiv 0, 1 \pmod 3$！
    2. **偶 $X$ 非主素数族（16 组）**：$\forall p \in \{3, 13, 29, 31, 41, 47, 71, 73\},\; 23X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$（全部偶 $X \in \mathbb{Z}$）！
    3. **奇 $X$ 主素数族（12 组）**：因奇 $X$ 强制 $2 \mid y$、约去 4 后残余本原范数变为 $2p$ 或 $2p^2$（移入非主类！），无条件证毕 $\forall p \in \{59, 101, 167, 173, 211, 223\},\; 23X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$（全部奇 $X \in \mathbb{Z}$）！
- **五窗口全高度湮灭总计**：$12 + 24 + 13 + 17 + 30 = \mathbf{96}$ **组无穷素数幂族**（累计 Round 27–31 达 $57 + 74 + 96 = \mathbf{227}$ 组！）。

### 突破四：五个小核窗口的零极小性结构阻碍与 170 条纯内核 $X > 10^8$ 全穷举（31,718 唯一 $X$ / 49,051 候选）
通过 4 套多态纯内核检查器（`checkPrimeAnySq` 覆 $d \in \{17, 23\}$、`checkPrime4Sq` 覆 $d = 19$、`checkTwoQSq` 覆 $d = 22$、`check21Sq` 覆 $d = 21$）与 **170 条**默认心跳安全 `by decide` 证书（单条严格 $\le 400$ 次判定），在零 `hmin` 下完成全部五个窗口的 $X \le 10^8$ 穷举：

| 小核窗口（零 `hmin`） | 强制定理模数 | 唯一 $X$ / 模 8 候选数（$X \le 10^8$） | 证书条数 | 无条件高度下界 | 击杀显式 ABC 界（$1/4$ / $1/5$） | $-1$ 侧结构阻碍与 $+1$ 侧代数湮灭 |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **`17*X² ± 1`** | $17 \mid X$（$+1$ 侧强迫 $68 \mid X$） | 6,105 / 9,913 | 31 | $n > 17 \times 10^{16}$ | $K_4 \le 744,\; K_5 \le 2{,}793$ | 偶 $X$ 强制 $68 \mid X,\, n \equiv 67 \pmod{68},\, p \equiv 3 \pmod 4$；$\mathbb{Z}[\sqrt{-17}]$（$C_4$）全 $X$ 禁立方 + 6+6 = **12 组** |
| **`19*X² ± 1`** | **两侧均强制 $76 \mid X$** | 5,721 / 7,134 | 26 | $n > 19 \times 10^{16}$ | $K_4 \le 758,\; K_5 \le 2{,}855$ | $n \equiv 75 \pmod{76},\, p \equiv 3 \pmod 4$ 奇幂；Heegner $\mathbb{Z}[\omega_{19}]$（$h=1$）全 $X$ 禁立方 + 14+10 = **24 组** |
| **`21*X² ± 1`** | **两侧均强制 $84 \mid X$** | 7,776 / 9,700 | 33 | $n > 21 \times 10^{16}$ | $K_4 \le 770,\; K_5 \le 2{,}913$ | $n \equiv 83 \pmod{84}$、**双强制素因子 $p \equiv 3 \pmod 4\,(p \ge 11,\, 1331 \mid n)$ 且 $q \equiv 2 \pmod 3\,(q \ge 5,\, 125 \mid n)$**；$\mathbb{Z}[\sqrt{-21}]$（$C_2\times C_2$，模 9 仅 2/54 类）全 $X$ 禁立方 + 7+6 = **13 组** |
| **`22*X² ± 1`** | $22 \mid X$ | 7,008 / 14,016 | 53 | $n > 22 \times 10^{16}$ | $K_4 \le 776,\; K_5 \le 2{,}940$ | $n \equiv 87 \pmod{88},\, p \equiv 3 \pmod 4$ 奇幂；$\mathbb{Z}[\sqrt{-22}]$（$C_2$）**偶奇全 $X$** 禁立方 + 10+7 = **17 组** |
| **`23*X² ± 1`** | $23 \mid X$（$-1$ 侧强迫 $92 \mid X$） | 5,108 / 8,288 | 27 | $n > 23 \times 10^{16}$ | $K_4 \le 782,\; K_5 \le 2{,}967$ | $-1$ 侧 $92 \mid X,\, n \equiv 91 \pmod{92},\, p \equiv 3 \pmod 4$；**首个类数 3 引擎** $\mathbb{Z}[\omega_{23}]$（$C_3$）湮灭 **30 组**（含奇 $X$ 下 $\ne y^3, 16y^3$） |
| **合计** | 5 个窗口 | **31,718 / 49,051** | **170** | **$17\text{--}23 \times 10^{16}$** | **$K_4 \le 782,\; K_5 \le 2{,}967$** | **96 组**无穷素数幂族全高度湮灭 |

### 突破五：Round 31 统一零极小性主定理——将剩余一般 `k = 1` Pell 核推高至 $a_0', b_0' \ge 26,\; a_0' b_0' \ge 754$
- **Lean 定理**：[`round31_small_core_le23_master`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20554)

对**任意**规范 3-full 相邻见证 $W$（**零 `hmin`**），在排除平方端点 $\{1\}$ 及 Round 26–28 与 Round 31 全部 15 个非平凡小核 $\{2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23\}$ 后，因 $24, 25, 27, 28$ 均非无平方，互素无平方核 $(a_0', b_0')$ 自动跳过 $\{24, 25, 27, 28\}$，无条件强制：
$$
26 \le a_0',\qquad 26 \le b_0',\qquad 754 \le a_0' b_0'
$$
（最小剩余互素无平方核对为 $(26, 29)$，乘积 $754$，较 Round 26 的 $30$ 抬升 **$25.13\times$**、较 Round 27 的 $110$ 抬升 **$6.85\times$**、较 Round 28 的 $323$ 抬升 **$2.33\times$**！）。

---

## 3. 28 条公开主定理完整行号与公理审计索引

全部 28 条定理在 [SmallCoreLe23Obstructions.lean](../../erdos366_bare/SmallCoreLe23Obstructions.lean) 中均已执行 `#print axioms`，依赖严格为 `[propext, Classical.choice, Quot.sound]`：

1. [`not3FullLe23e16_sound`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L14677)
2. [`seventeen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15821)
3. [`twentyone_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15837)
4. [`twentytwo_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L15853)
5. [`z17_cube_mod9_all`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16004)
6. [`z21_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16017)
7. [`z22_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16031)
8. [`zd_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16311)
9. [`seventeen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16536)
10. [`twentyone_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16574)
11. [`twentytwo_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L16613)
12. [`nineteen_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17032)
13. [`w19_cube_mod9`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17172)
14. [`wc19_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17427)
15. [`nineteen_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17651)
16. [`wc_c6_prim_div_cube`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L17960)
17. [`twentythree_times_square_add_one_class3_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L18303)
18. [`seventeen_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19135)
19. [`seventeen_times_square_unconditional_gt_17e16`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19222)
20. [`nineteen_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19382)
21. [`nineteen_times_square_unconditional_gt_19e16`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19462)
22. [`twentyone_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19645)
23. [`twentyone_times_square_unconditional_gt_21e16`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L19750)
24. [`twentytwo_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20011)
25. [`twentytwo_times_square_unconditional_gt_22e16`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20101)
26. [`twentythree_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20291)
27. [`twentythree_times_square_unconditional_gt_23e16`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20381)
28. [`round31_small_core_le23_master`](../../erdos366_bare/SmallCoreLe23Obstructions.lean#L20554)

---

## 4. 剩余真正数学瓶颈与下一步路线

- **本轮已证明 vs 仍开放**：
  - 已无条件清除全部 16 个无平方小核 $a_0', b_0' \le 23$ 在 $X \le 10^8$ 内的全部相邻 3-full 候选，并以 $h \in \{1, 2, 3, 4\}$ 无理想虚二次域引擎累计湮灭 **227 组**全域素数幂乘子；
  - 剩余开放区域包含：① 单个固定小核在 $X > 10^8$ 的高高度无穷区域（需一般化 Baker 对数线性型 / 椭圆曲线秩界或更强全域下降）；② 剩余一般 `k = 1` 核 $a_0', b_0' \ge 26,\; a_0' b_0' \ge 754$；③ `k = 3` 全分支 Regime I（$> 16\times 10^{72}$）、Regime II（$> 432\times 10^{72}$）与 Regime III 通用非平方态（$> 16\times 10^{36}$）。
- **自然下一步选项（Round 32）**：
  1. **路线 A（继续推进 `k = 1` 小核至 $\le 35$）**：攻克接下来五个无平方核 $a_0', b_0' \in \{26, 29, 30, 31, 33\}$（其中 $\mathbb{Q}(\sqrt{-26}), \mathbb{Q}(\sqrt{-29})$ 类数 $h = 6$ 首探 $6$-类群，$\mathbb{Q}(\sqrt{-31})$ 类数 $h = 3$ 复用本轮类数 3 引擎，$\mathbb{Q}(\sqrt{-30}), \mathbb{Q}(\sqrt{-33})$ 类数 $h = 4$ 复用 $C_2 \times C_2$ 引擎），将残余一般 Pell 核无条件推至 $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$（跳过 36 后为 $(34, 35)$）；
  2. **路线 B（深化 `k = 3` Regime III 通用非平方态）**：利用 `k = 3` 离-3 耦合方程 $(4V'+1)(4V'+3)$ 的 3-full 双侧四次 / 六次 Thue 下降，将 Regime III 门槛从 $16 \times 10^{36}$ 进一步推升或新增极小反例关闭族；
  3. **路线 C（深化全局 3-full 无条件高度扫描）**：将全局原猜想无条件高度下界从 Round 29 的 $10^{12}$ 进一步推升至 $10^{13}\text{--}10^{14}$（直接抬高所有分支的统一底线）。
