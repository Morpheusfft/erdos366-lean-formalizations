# Round 32：`k = 1` 小核窗口 $a_0', b_0' \in \{26, 29, 30, 31, 33\}$ 的首个类数 6 无理想引擎、$C_2 \times C_2$ / $C_3$ 全域湮灭与残余核 $a_0' b_0' \ge 1{,}190$

> **严格诚实性声明（Four-Layer Honesty Boundary）**
> - 原开放猜想 `Erdos366.erdos_366.variants.weaker`（[Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9)）仍**完全未改动、含 `sorry`、数学上依然开放**。
> - 本轮（Round 32）在**零极小性假设 `hmin`、零 `Squarefree a'/b'`、零 Mathlib** 下，一次性攻克 `k = 1` 规范无平方 Pell 核的接下来**五个**最小窗口 **$a_0', b_0' \in \{26, 29, 30, 31, 33\}$**（$26X^2 \pm 1$、$29X^2 \pm 1$、$30X^2 \pm 1$、$31X^2 \pm 1$、$33X^2 \pm 1$）：
>   1. 将纯内核非 3-full 判定引擎推进至 **$33 \times 10^{16} + 1$**（145 个已证素数 $2\text{--}829$，$839^6 = 348{,}796{,}216{,}188{,}498{,}961 > 33 \times 10^{16} + 1$）；
>   2. 统一构建指数-2 克莱因四元群（$C_2 \times C_2,\; h = 4$）无理想引擎 $\mathbb{Z}[\sqrt{-30}]$ 与 $\mathbb{Z}[\sqrt{-33}]$：利用万能平方降范引理 $k \mid \pi^2$ 无条件证明全部正整数 $X \ge 1$（偶奇全覆）下 $30X^2 + 1 \ne y^3$ 与 $33X^2 + 1 \ne y^3$，证毕 $\mathbb{Z}[\sqrt{-30}]/9$ 单位立方仅占 **2/54 个类**（$\pm 1 \pmod 9$）及模 9 / 模 $p$ 三次互反 **37 组**全域湮灭（含 $30X^2+1$ 偶奇全 $X \in \mathbb{Z}$ 16 组与 $33X^2+1$ 偶 $X$ 21 组）；
>   3. 首次突破**类数 6（$\mathrm{Cl} \cong C_6$，$3 \mid h$ 且 $2 \mid h$ 双重非 UFD）无理想算术引擎** $\mathbb{Z}[\sqrt{-26}]$ 与 $\mathbb{Z}[\sqrt{-29}]$：零 Dedekind 理想即证毕万能立方商定理 `zd_c6_prim_div_cube`（$N(\alpha) = M y^3 \implies \exists$ 本原 $\eta,\; N(\eta) \in \{M, 2M\}$），配合线性二分非表示核验器 `checkZDNoPrimRep` 一举湮灭 **44 组**无穷族（$26X^2 + 1$ 偶奇全 $X \in \mathbb{Z}$ 22 组 + $29X^2 + 1$ 偶 $X$ 22 组，涵盖 $3y^3, 9y^3, 5y^3, 25y^3$ 等极小素数）；
>   4. 构建类数 3（$C_3,\; c = 8$）无理想引擎 $\mathbb{Z}[\frac{1+\sqrt{-31}}{2}]$，利用 $m = 3$ 模同余空真及 8-倍商提升 `w31_div8_step` 证毕万能立方商定理 `wc_c8_prim_div_cube`，无条件湮灭 **38 组**无穷族（含奇 $X$ 下 $31X^2+1 \ne y^3, 16y^3$、20 组偶 $X$ 非主素数族与 16 组奇 $X$ 主素数族）；五窗口全高度湮灭总数达 **119 组**（累计 Rounds 27–32 达 **346 组**！）；
>   5. 以 5 套纯内核检查器与 **184 条**默认心跳安全 `by decide` 证书穷举全部五个窗口 $X \le 10^8$ 的 **29,434 个唯一 $X$ / 51,629 个模 8 存活候选**（零命中），无条件将五个窗口推至 **$26/29/30/31/33 \times 10^{16} < n$**，并将剩余一般 `k = 1` 规范无平方 Pell 核无条件推高至 **$34 \le a_0',\; 34 \le b_0',\; 1{,}190 \le a_0' b_0'$**（自动跳过非无平方的 $32 = 2^5$，最小剩余互素无平方对为 $(34, 35)$）。
> - 五个窗口各自高于 $26\text{--}33 \times 10^{16}$ 的高高度区域以及一般核 $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$ **仍然开放**。Round 21–31 既有基线文件及 `oai_abc_erdos366/upstream_oai/` **零修改**。

---

## 1. 四层验证体系总览

| 验证层 | 交付文件 | 核心内容与状态 |
| :--- | :--- | :--- |
| **Layer 1 (Bare Lean 4.33.1)** | [SmallCoreLe33Obstructions.lean](../../erdos366_bare/SmallCoreLe33Obstructions.lean) | 20,349 行独立单文件（1,241,838 字节，908 条声明），`import Lean` ONLY，零 Mathlib、零 `Real`/`Real.sqrt`、零 `nlinarith`、零 `native_decide`、零 `set_option`、零 `sorry`、**200 条**本轮纯内核 `by decide` 证书（16 条素数覆盖 / 模 9 / 立方互反 / 类数 6 & 类数 3 非表示证书 + 184 条高度穷举证书，全部在默认心跳内）；清空 `LEAN_PATH` 全量冷编译 **`R32_STANDALONE_EXIT=0`**（耗时 `00:09:36.39`，**0 错误，0 警告**），全部 **24 条**公开主定理 `#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]` |
| **Layer 2 (独立 Python + PARI/GP 2.19.1)** | [small_core_le33_obstructions_cert.py](../../certs/small_core_le33_obstructions_cert.py) | 独立证书全绿（`PARI_R32_ALL_OK=1`, `IDEAL_FREE_IDENTITIES_OK=1`, `LOCAL_ANNIHILATIONS_OK=119 (26:22, 29:22, 30:16, 31:38, 33:21)`, `EXHAUSTION_1E8_OK=1 (unique_X=29434, mod8_cands=51629, hits=0)`, `ABC_AND_RESIDUAL_CORE_OK=1 (min_core=34, min_prod=1190)`, `ALL_ROUND32_CERTS_PASSED=1`，耗时 `0.22s`），含 PARI/GP 2.19.1 `bnfinit` 类群结构核验 |
| **Layer 3 (中文数学与形式化报告)** | [small_core_le33_obstructions.md](./small_core_le33_obstructions.md) | 本文件，完整记录 5 个核心数学与形式化突破、24 条主定理行号索引与剩余真正瓶颈 |
| **Layer 4 (原猜想与基线边界)** | [Erdos366.erdos_366.variants.weaker.lean](../../proofs/Erdos366.erdos_366.variants.weaker.lean#L9) | `sorry` 原样保留；Round 21–31 独立基线与 `oai_abc_erdos366/upstream_oai/` 零改动 |

---

## 2. 本轮五大数学与形式化突破（全部纯整数形式化，零 `hmin`）

### 突破一：单引擎纯内核非 3-full 判定直达 $33 \times 10^{16} + 1$（145 个已证素数）
- **Lean 定理**：[`not3FullLe33e16_sound`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L14677)
- **原理与验证**：在既有 `primesPart1`（$2\text{--}269$）与 `primesPart2`（$271\text{--}619$）后追加 31 个素数 `primesPart2c = [631..829]`，经纯内核证书 `cert_covers_part2c` 证毕区间 $[631, 838]$ 完整覆盖（共 **145 个**已证素数）。因 $839^6 = 348{,}796{,}216{,}188{,}498{,}961 > 33 \times 10^{16} + 1$，剥离 145 个素数后的任意 3-full 余数必退化为 $q^3, q^4, q^5$（$q \ge 839$，界值 $839^3 = 590{,}589{,}719,\; 839^4 = 495{,}504{,}774{,}241,\; 839^5 = 415{,}728{,}505{,}588{,}199$），配合深度-10 二分逆元器 `findInvMod`（支持全部素数 $p < 1024$）与结构递归平方根下界二分器 `bsearchSq`（`fuel = 10, hi = 900`，彻底规避 `Nat.sqrt` 阻塞），单引擎覆盖全部五个窗口直达 $X = 10^8$。

### 突破二：统一指数-2 克莱因四元群（$C_2 \times C_2,\; h = 4$）引擎——$\mathbb{Z}[\sqrt{-30}]$ 与 $\mathbb{Z}[\sqrt{-33}]$
- **Lean 定理**：
  - [`thirty_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15606)（**全部正整数 $X \ge 1$，偶奇全覆**！因 $30X^2 + 1$ 恒奇，直接入 $\mathbb{Z}[\sqrt{-30}]$ 下降）
  - [`thirtythree_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15613)（**全部正整数 $X \ge 1$，偶奇全覆**！偶 $X$ 入 $\mathbb{Z}[\sqrt{-33}]$ 下降，奇 $X$ 满足 $33X^2 + 1 \equiv 2 \pmod 4 \ne y^3$）
  - [`z30_cube_mod9`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15733)（$(\mathbb{Z}[\sqrt{-30}]/9)^\times$ **超强压缩律**——全部 54 个单位的立方仅落入 **2 个类** $\pm 1 \pmod 9$！）
  - [`z33_cube_mod9`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15747)（$(\mathbb{Z}[\sqrt{-33}]/9)^\times$：6/54 立方类，实部恒满足 $a \equiv \pm 1 \pmod 9$）
  - [`zd_c2c2_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16013)（统一 $d \in \{30, 33\}$ 模 9 + 模 $p$ 三次互反总判据）
  - [`thirty_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16213)（8 组 $p y^3$ + 8 组 $p^2 y^3$ = **16 组，偶奇全 $X \in \mathbb{Z}$ 成立**！）
  - [`thirtythree_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16253)（10 组 $p y^3$ + 11 组 $p^2 y^3$ = **21 组**）
- **纯整数 $C_2 \times C_2$ 关键机制**：
  - 统一约化下降 `zd_c2c2_descent` 只需基础情况 $m \le 6$（$m \ge 7 \implies 4(r'^2 + d) \le m^2 + 132 < 4m^2$ 严格下降；$m = 4$ 模 4 空真，$d = 30$ 时 $m = 6$ 模 36 给出 $N = 2\cdot 6$ 或 $3\cdot 6$ 等），导出 $N(\pi) = k m$，$k \in \{1, 2, 3, 5\}$（$d=30$）或 $k \in \{1, 2, 3, 6\}$（$d=33$）；
  - 因类群指数为 2，每个类代表 $k$ 均满足纯整数平方整除引理 `zd_c2c2_sq_div_k`：$k \mid N(\pi) \implies k \mid \pi^2$，从而一步构造本原 4 次幂元素 `zd_c2c2_build_fourth`（$N(\delta) = y^4$），推得精确立方分解 `zd_c2c2_prim_cube_norm_is_cube`；
  - **两环模 $p$ 全域湮灭素数列表（合计 37 组）**：
    - **$30X^2 + 1$（全部 $X \in \mathbb{Z}$）**：$p y^3$ 禁止 $\{79, 151, 199, 241, 409, 439, 601, 631\}$；$p^2 y^3$ 禁止 $\{31, 79, 199, 271, 409, 439, 601, 631\}$；
    - **$33X^2 + 1$（偶 $X$）**：$p y^3$ 禁止 $\{37, 157, 181, 229, 313, 397, 421, 433, 577, 661\}$；$p^2 y^3$ 禁止 $\{37, 97, 157, 181, 229, 313, 397, 421, 433, 577, 661\}$。

### 突破三：本项目首个类数 6（$\mathrm{Cl} \cong C_6$）无理想算术引擎——$\mathbb{Z}[\sqrt{-26}]$ 与 $\mathbb{Z}[\sqrt{-29}]$
- **Lean 定理**：
  - [`zd_c6_prim_div_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16748)（**类数 6 万能立方商定理**）：对 $d \in \{26, 29\}$（$\mathrm{Cl}(\mathbb{Q}(\sqrt{-d})) \cong C_6$，同时兼具 $2 \mid h$ 与 $3 \mid h$！），任意理想的三次幂 $\mathfrak{I}^3$ 落入 2-挠子群 $\{[1], [\mathfrak{p}_2]\}$。我们完全绕过理想理论，用纯整数下降 `zd_c6_descent`（$k \in \{1, 2, 3, 5\}$）+ 二进约化 `zd_c6_even_prod_div2` + 显式三次商恒等式 `zd_c6_div27_step`（$d=26: u = 1 \pm \sqrt{-26},\; N=27$；$d=29: u = 5 \mp \sqrt{-29},\; N=54$）与 `zd_c6_div125_step`（$d=26: u = 4 \mp 3\sqrt{-26},\; N=250$；$d=29: u = 3 \mp 2\sqrt{-29},\; N=125$）直接构造出任意奇 $y$ 的精确立方或双倍立方因子 `zd_c6_build_cube`（$N(\delta) \in \{y^3, 2y^3\}$），从而证毕：
    > **对 $d \in \{26, 29\}$、任意本原 $\alpha \in \mathbb{Z}[\sqrt{-d}]$ 与任意奇正整数 $M, y \ge 1$，只要 $N(\alpha) = M \cdot y^3$，必存在本原元素 $\eta \in \mathbb{Z}[\sqrt{-d}]$ 使 $N(\eta) = M \lor N(\eta) = 2M$！**
  - 配合结构递归线性二分非表示核验器 `checkZDNoPrimRep`（同时证毕 $M$ 与 $2M$ 均无本原表示，毫秒级过 `by decide`），证毕：
    - [`twentysix_times_square_add_one_class6_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17070)（**22 组无穷族，偶奇全 $X \in \mathbb{Z}$ 成立**！）：$\forall p \in \{3, 5, 7, 17, 37, 43, 47, 71, 109, 131, 139\}$，$26X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$（涵盖 $3y^3, 9y^3, 5y^3, 25y^3, 7y^3, 49y^3$！）；
    - [`twentynine_times_square_add_one_class6_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17113)（**22 组偶 $X$ 无穷族**！）：$\forall p \in \{3, 5, 11, 13, 31, 43, 47, 53, 79, 109, 149\}$，$29X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$（涵盖 $3y^3, 9y^3, 5y^3, 25y^3, 11y^3, 121y^3, 13y^3, 169y^3$！）。

### 突破四：类数 3 无理想引擎 $\mathbb{Z}[\frac{1+\sqrt{-31}}{2}]$（$c = 8,\; C_3$）与 184 条纯内核 $X > 10^8$ 全穷举
- **类数 3 引擎 $d = 31$（$c = 8,\; h = 3,\; \mathrm{Cl} \cong C_3$）Lean 定理**：
  - [`wc_c8_prim_div_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17414)（类数 3 万能立方商定理）：在 $\mathbb{Z}[\frac{1+\sqrt{-31}}{2}]$ 中，约化下降 `wc_c8_h3_descent` 的 $m = 3$ 支模 3 恒空真（$r^2 + r + 8 \equiv 2 \pmod 3$ 无解），仅需 $k \in \{1, 2\}$！配合显式 8-倍商恒等式 `w31_div8_step`（$2 \mid a \implies 8 \mid (1-\omega)\pi^3$；$2 \mid a+b \implies 8 \mid \omega \pi^3$，$N(1-\omega) = N(\omega) = 8$）证毕任意本原 $\alpha$ 满足 $N(\alpha) = M y^3 \implies \exists$ 本原 $\eta,\; N(\eta) = M$（**偶奇 $M, y$ 全覆**！）。
  - [`thirtyone_times_square_add_one_class3_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17734) 一举湮灭 **38 组无穷族**：
    1. **奇 $X$ 二进基态（2 组）**：$\forall \text{奇 } X \in \mathbb{Z},\; 31X^2 + 1 \ne y^3$（$M = 2$ 非表示）且 $\ne 16 y^3$（$M = 4$ 非表示），关闭 $v_2 \equiv 0, 1 \pmod 3$；
    2. **偶 $X$ 非主素数族（20 组）**：$\forall p \in \{5, 7, 19, 41, 59, 71, 97, 101, 103, 107\},\; 31X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$；
    3. **奇 $X$ 主素数族（16 组）**：$\forall p \in \{47, 67, 131, 149, 173, 227, 283, 293\},\; 31X^2 + 1 \ne p y^3$ 且 $\ne p^2 y^3$。
- **五窗口全高度湮灭总计**：$22 + 22 + 16 + 38 + 21 = \mathbf{119}$ **组无穷素数幂族**（累计 Rounds 27–32 达 $57 + 74 + 96 + 119 = \mathbf{346}$ 组！）。
- **五个小核窗口的零极小性结构阻碍与 184 条纯内核 $X > 10^8$ 全穷举（29,434 唯一 $X$ / 51,629 候选）**：
  通过 5 套纯内核检查器（`checkTwoQSq` 覆 $d = 26$、`checkPrime4Sq` 覆 $d = 29$、`check30Sq` 8-路叶覆 $d = 30$、`checkPrimeAnySq` 覆 $d = 31$、`check33Sq` 4-路叶覆 $d = 33$）与 **184 条**默认心跳安全 `by decide` 证书（单条严格 $\le 400$ 次判定），在零 `hmin` 下完成全部五个窗口的 $X \le 10^8$ 穷举：

| 小核窗口（零 `hmin`） | 强制定理模数 | 唯一 $X$ / 模 8 候选数（$X \le 10^8$） | 证书条数 | 无条件高度下界 | 击杀显式 ABC 界（$1/4$ / $1/5$） | $-1$ 侧结构阻碍与 $+1$ 侧代数湮灭 |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **`26*X² ± 1`** | $26 \mid X$ | 6,348 / 12,696 | 47 | $n > 26 \times 10^{16}$ | $K_4 \le 798,\; K_5 \le 3{,}040$ | $n \equiv 103 \pmod{104},\, p \equiv 3 \pmod 4$ 奇幂；**首个类数 6 引擎** $\mathbb{Z}[\sqrt{-26}]$（$C_6$）**偶奇全 $X$** 湮灭 **22 组** |
| **`29*X² ± 1`** | **两侧均强制 $116 \mid X$** | 4,463 / 5,560 | 22 | $n > 29 \times 10^{16}$ | $K_4 \le 813,\; K_5 \le 3{,}107$ | $n \equiv 115 \pmod{116},\, p \equiv 3 \pmod 4$ 奇幂；类数 6 $\mathbb{Z}[\sqrt{-29}]$（$C_6$）偶 $X$ 湮灭 **22 组** |
| **`30*X² ± 1`** | $30 \mid X$ | 8,348 / 16,696 | 59 | $n > 30 \times 10^{16}$ | $K_4 \le 818,\; K_5 \le 3{,}129$ | $n \equiv 119 \pmod{120}$、**双强制素因子 $p \equiv 3 \pmod 4\,(p \ge 7,\, 343 \mid n)$ 且 $q \equiv 2 \pmod 3\,(q \ge 11,\, 1{,}331 \mid n)$**；$\mathbb{Z}[\sqrt{-30}]$（$C_2\times C_2$，模 9 仅 2/54 类）**偶奇全 $X$** 禁立方 + **16 组** |
| **`31*X² ± 1`** | $31 \mid X$（$-1$ 侧强迫 $124 \mid X$） | 4,298 / 6,976 | 24 | $n > 31 \times 10^{16}$ | $K_4 \le 822,\; K_5 \le 3{,}149$ | $-1$ 侧 $124 \mid X,\, n \equiv 123 \pmod{124},\, p \equiv 3 \pmod 4$；类数 3 $\mathbb{Z}[\omega_{31}]$（$C_3$）湮灭 **38 组**（含奇 $X$ 下 $\ne y^3, 16y^3$） |
| **`33*X² ± 1`** | $33 \mid X$（$+1$ 侧强迫 $132 \mid X$） | 5,977 / 9,701 | 32 | $n > 33 \times 10^{16}$ | $K_4 \le 831,\; K_5 \le 3{,}189$ | 偶 $X$ 强制 $132 \mid X,\, n \equiv 131 \pmod{132}$、**双强制素因子 $p \equiv 3 \pmod 4\,(p \ge 7)$ 且 $q \equiv 2 \pmod 3\,(q \ge 5)$**；$\mathbb{Z}[\sqrt{-33}]$（$C_2\times C_2$）全 $X$ 禁立方 + **21 组** |
| **合计** | 5 个窗口 | **29,434 / 51,629** | **184** | **$26\text{--}33 \times 10^{16}$** | **$K_4 \le 831,\; K_5 \le 3{,}189$** | **119 组**无穷素数幂族全高度湮灭 |

### 突破五：Round 32 统一零极小性主定理——将剩余一般 `k = 1` Pell 核推高至 $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$
- **Lean 定理**：[`round32_small_core_le33_master`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L20187)

对**任意**规范 3-full 相邻见证 $W$（**零 `hmin`**），在排除平方端点 $\{1\}$ 及 Rounds 26–28、31–32 全部 20 个非平凡小核 $\{2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33\}$ 后，因 $32 = 2^5$ 非无平方，互素无平方核 $(a_0', b_0')$ 自动跳过 $\{4, 8, 9, 12, 16, 18, 20, 24, 25, 27, 28, 32\}$，无条件强制：
$$
34 \le a_0',\qquad 34 \le b_0',\qquad 1{,}190 \le a_0' b_0'
$$
（最小剩余互素无平方核对为 $(34, 35)$，乘积 $1{,}190$，较 Round 26 的 $30$ 抬升 **$39.67\times$**、较 Round 27 的 $110$ 抬升 **$10.82\times$**、较 Round 28 的 $323$ 抬升 **$3.68\times$**、较 Round 31 的 $754$ 抬升 **$1.58\times$**！）。

---

## 3. 24 条公开主定理完整行号与公理审计索引

全部 24 条定理在 [SmallCoreLe33Obstructions.lean](../../erdos366_bare/SmallCoreLe33Obstructions.lean) 中均已执行 `#print axioms`，依赖严格为 `[propext, Classical.choice, Quot.sound]`：

1. [`not3FullLe33e16_sound`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L14677)
2. [`thirty_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15606)
3. [`thirtythree_times_square_add_one_ne_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15613)
4. [`z30_cube_mod9`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15733)
5. [`z33_cube_mod9`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L15747)
6. [`zd_c2c2_local_obstr_theorem`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16013)
7. [`thirty_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16213)
8. [`thirtythree_times_square_add_one_local_annihilations`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16253)
9. [`zd_c6_prim_div_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L16748)
10. [`twentysix_times_square_add_one_class6_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17070)
11. [`twentynine_times_square_add_one_class6_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17113)
12. [`wc_c8_prim_div_cube`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17414)
13. [`thirtyone_times_square_add_one_class3_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L17734)
14. [`twentysix_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L18656)
15. [`twentysix_times_square_unconditional_gt_26e16`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L18754)
16. [`twentynine_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L18907)
17. [`twentynine_times_square_unconditional_gt_29e16`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19000)
18. [`thirty_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19162)
19. [`thirty_times_square_unconditional_gt_30e16`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19584)
20. [`thirtyone_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19634)
21. [`thirtyone_times_square_unconditional_gt_31e16`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19723)
22. [`thirtythree_times_square_structural_obstructions`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19856)
23. [`thirtythree_times_square_unconditional_gt_33e16`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L19960)
24. [`round32_small_core_le33_master`](../../erdos366_bare/SmallCoreLe33Obstructions.lean#L20187)

---

## 4. 诚实边界与下一轮核心方向

- **尚未解决的真正数学障碍**：
  1. 尽管 `k = 1` 的 21 个最小规范核 $\{1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33\}$ 均已无条件推至 $10^{14}\text{--}33 \times 10^{16}$（平方端点至 $10^{22}$）且累计通过 $h \in \{1, 2, 3, 4, 6\}$ 无理想引擎湮灭 **346 组**无穷素数幂族，各自高于已验证下界的高高度多素因子 3-full 解（如 $d X^2 \pm 1 = p_1^{e_1} p_2^{e_2} \cdots$）仍需一般性 Baker / Thue–Mahler / 椭圆曲线整数点理论方可全域关闭；
  2. 一般 `k = 1` 残余核现已推至 $a_0', b_0' \ge 34,\; a_0' b_0' \ge 1{,}190$，下一个连续五核窗口为 $\{34, 35, 37, 38, 39\}$（其中 $\mathbb{Q}(\sqrt{-34}) \cong C_4$、$\mathbb{Q}(\sqrt{-35}) \cong C_2$、$\mathbb{Q}(\sqrt{-37}) \cong C_2$、$\mathbb{Q}(\sqrt{-38}) \cong C_6$、$\mathbb{Q}(\sqrt{-39}) \cong C_4$，全部命中已完全掌握的 $C_2, C_4, C_6$ 无理想框架！攻克后残余核直达 $a_0', b_0' \ge 41,\; a_0' b_0' \ge 1{,}722$）；
  3. 另一条高价值独立主线是 **全局无条件 3-Full 相邻下界再跃升**（从 Round 29 的 $10^{12}$ 跃升至 $10^{13}\text{--}10^{14}$ 或攻克 `k = 5, 7` 五次/七次分圆耦合丢番图闭合）。
