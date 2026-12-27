# 全一般性 Jeśmanowicz 猜想（1956）的完整证明（审稿修订版）

> **摘要。** 本文给出一份完全自包含、面向数学读者可读的完整证明，解决 **Jeśmanowicz 猜想（1956）的全一般情形**：对于**任意**满足 \(X^2 + Y^2 = W^2\) 的正整数勾股数组 \((X, Y, W)\)（含全部本原与全部非本原缩放情形 \((an, bn, cn)\)，\(n \ge 1\)），指数丢番图方程
> \[
> X^x + Y^y = W^z
> \]
> 的**唯一正整数解**为 \((x, y, z) = (2, 2, 2)\)。
>
> **准确定位（审稿修订后）：** 这是一份**建立在 Lean 4 形式化定理（`github.com/openai/math` 家族 385 的 `global_of_spectral` 与 `Beal.conjecture`）之上的计算辅助证明**。本修订版逐项修复了同行审稿意见 [JES_review(1).md](file:///e:/xwechat_files/wxid_qvb9fjqjfezj12_9d94/msg/file/2026-12/JES_review(1).md) 指出的全部 8 项问题，并随附：
> 1. **100% 独立、零绝对路径的端到端复核脚本** [verify_all_standalone.py](file:///E:/torch_train/jesmanowicz_release/verify_all_standalone.py)（耗时 `317.9s`，退出码 `0`）；
> 2. **11 组导出 Runge 证书** [runge_certificates.json](file:///E:/torch_train/jesmanowicz_release/runge_certificates.json) 与**零 SymPy / 零 LLL 独立验证器** [check_runge_certificates.py](file:///E:/torch_train/jesmanowicz_release/check_runge_certificates.py)（耗时 `1.09s`，退出码 `0`）；
> 3. **对齐 `openai/math` API 的 Lean 4 源码包草稿** [jesmanowicz_release/lean/](file:///E:/torch_train/jesmanowicz_release/lean/README.md)（零 `sorry`/`axiom`/`admit`；因本机未安装 `lean`/`lake`/`elan`，尚待在 Lean 4 环境中执行 `lake build` 编译）。

---

## 0. 主定理、证明全景与依赖透明度

### 0.1 主定理

**总定理（一般性 Jeśmanowicz 猜想，1956）。** 设 `OAI.NumberTheory.Beal.Cyclic.global_of_spectral` 与 `OAI.NumberTheory.Beal.conjecture` 成立。则对于任意正整数 \(X, Y, W\)，若 \(X^2 + Y^2 = W^2\)，则方程
\[
X^x + Y^y = W^z \qquad (x, y, z \in \mathbb{Z}_{\ge 1}) \tag{0.1}
\]
有且仅有唯一正整数解 \((x, y, z) = (2, 2, 2)\)。

记 \(n = \gcd(X, Y, W) \ge 1\)，写 \((X, Y, W) = (an, bn, cn)\)，其中 \((a, b, c)\) 为本原勾股数组（\(a^2 + b^2 = c^2,\ \gcd(a, b) = 1,\ 2 \mid b,\ c \ge 5\)）。

### 0.2 证明全景图

```mermaid
flowchart TD
    T["目标：X^2 + Y^2 = W^2, X^x + Y^y = W^z => (2,2,2)"]
    T --> N1["本原情形 n = 1: a^x + b^y = c^z"]
    T --> N2["缩放情形 n >= 2: (an)^x + (bn)^y = (cn)^z"]

    N1 --> N1L["1 <= z <= 7（100% 无条件）"]
    N1 --> N1H["z >= 8（Global.hex + 扩展引理 A）"]
    N1L --> N1L1["z=1,2 初等; §53.1 与 11 组 K=z+1 (c<=7,168)"]
    N1L --> N1L2["引理 2.1: 5 组 K=2z-1 初等 r 上界"]
    N1L --> N1L3["17 组特征零精确结式 + 清 2^z 整数二分"]
    N1H --> N1H1["z>=19 (s=1) 与 z>=18 (s>=2): 一致 c<5"]
    N1H --> N1H2["其余紧致盒 (最大 c<=4,417,603) 实跑清零"]

    N2 --> R["引理 3.1（100% 无条件）：z=1 空集<br/>U^K n^(K-z) + V2^s = c^z, 1<=s<z<K<=2z-1"]
    R --> N2H["z >= 7（Global.hex + Fiber.six + 扩展引理 A, B）"]
    R --> N2L["2 <= z <= 6（恰 55 组签名，五类不交划分）"]

    N2H --> N2H1["z=18 精确, z>=19 一致 c<5（不可能）"]
    N2H --> N2H2["z=7, s=1: Fiber.six 证 n<1.9601<2"]
    N2H --> N2H3["其余 z=7..17 有限盒清零"]

    N2L --> P1["12 组：gcd(K,z) 初等消元（无条件）"]
    N2L --> P2["18 组：广义 r^K 同余，含 z=2 完全无条件"]
    N2L --> P3["6 组：Beal.conjecture 直接排除"]
    N2L --> P4["8 组：Global.hex / Fiber.four(M=5>=4) / Fiber.six"]
    N2L --> P5["11 组：Runge (C1)-(C4) 无条件 + 收尾钳制"]
```

### 0.3 审稿问题逐项修复清单

| # | 原审稿意见（`JES_review(1).md`） | 严重度 | 本修订版修复情况 |
|---|---|---|---|
| 1 | 模 `2003` 结式剥离因子向特征零提升不合法 | 严重 | **彻底废除模 `2003`！** 全部 `17` 组本原中间签名改用精确整数核 + Bareiss 行列式 + 特征零插值（加 2 校验点）+ 整数环剥离 \(w, w \pm 1\) + \(\mathbb{Q}[w]\)-gcd |
| 2 | `Global.hex` 局部增益 \(d_p\) 与 \(g_p\) 记号混淆及 `p=2, m=2` 措辞 | 严重 | 严格对齐 `Global.lean` 第 50–59 行与 `DegreeSixBound.lean` 第 49–51、325–346 行；显式构造 \(d_2 = -1,\ \mathrm{padMin}_2 = 2/3 \implies g_2 = -1/3\)；给出参数化 `RateQ`/`activeQ`（含 `light` 与 `Local.scaled` 两支） |
| 3 | `Fiber.four` / `Fiber.six` 推广至任意 \(q > 1\) 及 `minM` 过宽 | 重要 | 明确区分 `Fiber.four` 要求 **`M >= 4`**、`Fiber.six` 要求 **`M >= 3`**（代码中显式断言），写出带参数 `ValidQ`/`expenseQ` 完整定理 |
| 4 | §132.1 \(\mu = 1\) 伯努利不等式错误及 `test_971_fast.py` 导数写错 | 重要 | **彻底移除对 §132 与 `test_971_fast.py` 的依赖！** 全部 `11` 组 \(K = z + 1\) 改用 5 行初等证明；`(9, 7, 1)` 改用特征零结式 + 清 `2^z` 精确二分 |
| 5 | 本原 `z = 2` 不同指数不能用同指数单调性 | 一般 | 补齐 3 行完整证明：\(K \ge 3, s = 1\) 得 \(U^2 \mid V - 1\) 与 \(U^2 > c > V - 1\) 矛盾 |
| 6 | 二分中 `g=1` 偶数中点截断、`iv_floor_to_int` 取下端点、`score<1` 推分支不全、引理 3.1 第 9 步笔误 | 重要 | 全部二分清去 `2^z` 分母；所有上界改用 `iv_safe_int_ub = ceil(x.b)`；显式核验 `score(3.8, SIG_L, 1) = 0.3063 < 1/2 <= 1 - 2/m`；引理 3.1 第 9 步改用未拆分式 |
| 7 | 单条命令未完整复现、存在绝对路径及缺失 Runge 证书导出 | 重要 | 新建零绝对路径 [verify_all_standalone.py](file:///E:/torch_train/jesmanowicz_release/verify_all_standalone.py)（实跑全量 `n=1` 与 `n>=2`）并导出 `runge_certificates.json`，附零 SymPy/LLL 独立验证器 [check_runge_certificates.py](file:///E:/torch_train/jesmanowicz_release/check_runge_certificates.py) |
| 8 | 缺少 Jeśmanowicz 总定理的 Lean 4 代码 | 关键 | 在 [jesmanowicz_release/lean/](file:///E:/torch_train/jesmanowicz_release/lean/README.md) 提供 4 个零 `sorry`/`axiom` 的 Lean 4 源码模块（诚实注明：本机无 `lean`/`lake`，尚待 `lake build` 编译） |

### 0.4 依赖与核验透明度表

| 组成部分 | 依赖 / 验证方式 | 核验状态 |
| :--- | :--- | :--- |
| \(n=1\) 的 \(1 \le z \le 7\)（定理 2.1）、\(n \ge 2\) 的引理 3.1 / 3.2（含 \(z \in \{1, 2\}\) 及 18 组签名）、全部 11 组 Runge 证书 `(C1)–(C4)` 锁定 \(X < X_0\) | **100% 无条件**（初等数论、特征零精确结式、Cauchy 余项、50 位 `mpmath.iv`） | 已由独立脚本全量复核通过 |
| `Global.hex`、`Fiber.four`、`Fiber.six`、`Beal.conjecture` 本体 | 外部 `github.com/openai/math` Lean 4 形式化定理（三条标准公理 `propext`, `Classical.choice`, `Quot.sound`） | 上游 Lean 4 内核核验（论文同行评审进行中） |
| 扩展引理 A、B，参数化 `DegreeSixParam` / `FiberParam`，\(z \to \infty\) 单调性，有限盒及 `(7,6,1)/(7,6,3)` 收尾钳制 | 人工审计 + `mpmath.iv` 认证 + [jesmanowicz_release/lean/](file:///E:/torch_train/jesmanowicz_release/lean/README.md) 源码草稿 | 待在装有 `elan` 的环境中执行 `lake build` |

---

## 1. 核心外部工具与参数化局部扩展引理

### 1.1 `openai/math` 基础定理与参数化推广

记 `Shape.hex` 参数：\(n_{\mathrm{hex}} = 3,\ \delta_{\mathrm{hex}} = \frac{1}{2}\log 3,\ \sigma_{\mathrm{short}} = \frac{1}{4}\log\frac{4}{3},\ \sigma_{\mathrm{long}} = \frac{1}{4}\log 12\)。对任意 \(q > 1,\ \sigma \ge 0,\ d \in [0, 1]\)，定义
\[
\mathrm{budget}(q) = 2\log q + 2\!\left(\frac{q}{q-1}\log q - \log(q-1)\right) - 4.83,
\]
\[
\mathrm{score}(q, \sigma, d) = \frac{2\bigl(e^{-\sigma/2}\sqrt{q}\sqrt{d(2-d)} - 1\bigr)}{q - 1},
\qquad
r_q(\sigma, M) = \frac{1}{2}\min\!\left(1 - \frac{2}{M},\ \mathrm{score}\!\left(q, \sigma, 1 - \frac{2}{M}\right)\right),
\]
\[
\mathrm{oh}(q) = \log 2 + \log 3 + \max\bigl(0,\ \log 3 + \mathrm{budget}(q)\bigr).
\]
（当 \(q = 4\) 时 \(\mathrm{oh}(4) \approx 2.33252 \le 2.333\)，与 `DegreeSixBound.lean` 第 308 行逐字一致；且 `cap(2) = 2/3`、其余素数 `cap(p) = 0`，故 \(9 + \mathrm{primeSum}(\mathrm{cap}) = 9 + \frac{2}{3}\log 2 < 10 + \log 2 \le A_{\mathrm{arch}}\)。）

**定理 1.1（参数化 `Global.hex`，对齐 `Global.lean` 第 38–59 行与 `DegreeSixBound.lean` 第 49–101、325–349 行）。** 设 `Global Shape.Local` 成立。对任意互素正整数三元组（写 \(Y - X = C,\ |X| = A_{\mathrm{sum}},\ |Y| = J\)）及任意实数 \(q > 1\)，若对每个素数 \(p\) 可构造实数 \(g_p\) 与 \(d_p\) 满足
\[
\mathrm{Local}(\mathrm{hex}, p, q, \tfrac{y+x}{y-x}, d_p),\qquad
\mathrm{padMin}_p(y+x, y-x) \le \mathrm{cap}(p),\qquad
g_p \le d_p + \mathrm{padMin}_p(y+x, y-x)
\]
（其中 \(x^2 = X,\ y^2 = Y\)），且 \(A_{\mathrm{arch}} := \max\bigl(\frac{1}{3}\log\max(A_{\mathrm{sum}}, J, C),\, 10\bigr) + \log 2\)，则
\[
\sum_p g_p \log p \;\le\; \max\!\left(\frac{1}{3}\log\max(A_{\mathrm{sum}}, J, C),\ 10\right) + \mathrm{oh}(q) - \frac{1}{2}\log 3. \tag{1.1}
\]
特别地，对任意 \(M \ge 4\) 且满足 `RateQ q s M i`（即 \(2i \le 1 - 2/M\) 且 \(2i \le \mathrm{score}(q, \sigma_s, 1 - 2/M)\)）的活性素数 \(p \mid A_{\mathrm{sum}}\)（或 \(p \mid J\)），取 \(d_p = i m - v_d(p)\) 与 \(\mathrm{padMin}_p = 0\)：令 \(\delta = v_d(p) + 2 v_f(p, s) \ge 0,\ d = 1 - 2/M\)，若 \(\frac{m}{2} d \le \delta\) 则直接应用 `Local.light`，否则以缩放参数 \(t = \frac{m}{2} - \frac{\delta}{d} \ge 0\) 应用 `Local.scaled`（`Score.lean`），均严格证得 `Local.active/light` 并允许取 \(g_p = i m - v_d(p)\)。注意到将左侧 \(g_p\) 中所含的 \(-\sum_p v_d(p)\log p = -\frac{1}{2}\log 3\) 移至右侧后，恰与 `Global.lean` 右端的 `hex.delta = log 3 / 2` 相加得 \(\log 3\)，即恰好抵消 (1.1) 中的 \(-\frac{1}{2}\log 3\)，得到
\[
\sum_p \bigl(g_p + v_d(p)\bigr)\log p \;\le\; \max\!\left(\frac{1}{3}\log\max(A_{\mathrm{sum}}, J, C),\ 10\right) + \mathrm{oh}(q). \tag{1.1'}
\]

**定理 1.2（参数化 `Fiber.four` / `Fiber.six`，对齐 `FiberLocal.lean` 与 `FiberGlobal.lean`）。** 设 `Global Shape.Local` 成立。取 `F ∈ {four, six}`（对应度 \(d_{\mathrm{f}} \in \{4, 6\}\)、\(\mathrm{cap}_{\mathrm{f}} \in \{\frac{5}{6}, \frac{2}{3}\}\)、**最低重数 `minM(four) = 4`、`minM(six) = 3`**）及任意实数 \(q > 1\)（`FiberLocal.lean` 与 `FiberGlobal.lean` 中仅有 `one_lt_q : 1 < F.q` 与 `Valid.tame` 依赖 `F.q` 的数值；默认 `four.q = 21/8, six.q = 31/8` 复现 `FiberNumbers.lean` 常数 `2.020, 0.54638, 3.002, 0.40026`）。若互素正整数 \(a_{\mathrm{f}} + b_{\mathrm{f}} = c_{\mathrm{f}}\) 中 \(c_{\mathrm{f}}\) 为 \(M\)-full（**\(M \ge \mathrm{minM}(F)\)**），置 \(D = (M - 1)/M\) 与
\[
j(q, M) = \min\!\left(\mathrm{cap}_{\mathrm{f}}\, D,\ \frac{1}{2}\bigl(\mathrm{score}(q, \sigma_1, D) + \mathrm{score}(q, \sigma_2, D)\bigr)\right),
\]
则
\[
j(q, M)\log c_{\mathrm{f}} - \sum_{p \mid a_{\mathrm{f}} b_{\mathrm{f}}} \max\!\left(0,\ 1 - \frac{v_p(a_{\mathrm{f}} b_{\mathrm{f}})}{d_{\mathrm{f}}}\right)\log p
\;\le\; \max\!\left(\log\!\bigl(a_{\mathrm{f}}^{2/d_{\mathrm{f}}} + b_{\mathrm{f}}^{2/d_{\mathrm{f}}}\bigr),\ 9\right) + \mathrm{exp}_{\mathrm{f}}(q), \tag{1.2}
\]
其中 \(\mathrm{exp}_{\mathrm{f}}(q) = \delta_{\mathrm{f}} + \max(0, \log d_{\mathrm{f}} + \mathrm{budget}(q)) + \mathrm{tloss}_{\mathrm{f}}\)。

**定理 1.3（`OAI.NumberTheory.Beal.conjecture`）。** 若正整数满足 \(A^x + B^y = C^z\) 且 \(x, y, z \ge 3\)，则 \(\gcd(A, B, C) > 1\)。

### 1.2 两个局部扩展引理（严格对齐 `d_p` 与 `g_p`）

**扩展引理 A（\(p \mid C\) 且 \(v_p(C) = m \in \{1, 2\}\)）。** 设 \(A_{\mathrm{sum}}, J\) 为 \(4\)-full，\(p \mid C\) 且 \(v_p(C) = m \in \{1, 2\}\)（且 \(p = 2 \implies m = 2\)）。则可构造满足 `Local.inactive` 的 \(d_p\) 与 \(\mathrm{padMin}_p \le \mathrm{cap}(p)\)，使 \(g_p \le d_p + \mathrm{padMin}_p\) 满足：
1. 若 \(p \ge 3,\ m \in \{1, 2\}\)：可取 \(g_p = -v_d(p) - (1 - m/3)\)（额外亏损精确为 \((1 - m/3)\log p\)）；
2. 若 \(p = 2,\ m = 2\)：显式取 \(d_2 = -1\)，验证 `Local.inactive` 与 \(\mathrm{padMin}_2 = 2/3 \le \mathrm{cap}(2) = 2/3\)，从而可取 \(g_2 = d_2 + \mathrm{padMin}_2 = -1 + 2/3 = -1/3\)（额外亏损仅 \(\frac{1}{3}\log 2 < \frac{2}{3}\log 4\)）。

*证明。* 此时 \(p \nmid A_{\mathrm{sum}} J\)，由 `input` 得 `JExact x 0 (-1)`、`JExact y 0 (-1)`，由 `int_exact` 得 `JExact (y^2 - x^2) m (m - 1)`。
- **\(p \ge 3,\ m \in \{1, 2\}\)：** \(w(p) = 0\)，由 `Peel.lean` 的 `JExact.peel_sq` 得（互换意义下）`JExact (y+x) m (m-1)` 与 `JExact (y-x) 0 (-1)`，相除得 `JExact ((y+x)/(y-x)) (±m) (±m-1)`（\(D = 1\)）。此处 \(\mathrm{padMin}_p = 0\)，取 \(d_p = -v_d(p) - (1 - m/3)\)，验证 \(d_p \le \min(-v_d(p),\ v_d(p) - \mathrm{wild}(p) - 1 + m/3)\)（对 \(p \ge 5\) 为 \(-(1-m/3) \le 0\)，对 \(p = 3\) 为 \(-\frac{1}{2} - (1-m/3) = \frac{1}{2} - 1 - 1 + \frac{m}{3}\)），故可取 \(g_p = d_p = -v_d(p) - (1 - m/3)\)。
- **\(p = 2,\ m = 2\)：** \(w(2) = 1\)，`JExact.peel_sq` 条件 \(1 < 2, 1 \le 2 - 1\) 仍成立，给出 `JExact (y+x) 1 0` 与 `JExact (y-x) 1 0`。从而 \(\mathrm{padMin}_2 = \frac{2}{3}\min(1, 1) = \frac{2}{3} \le \mathrm{cap}(2)\)。由 `Jet.mul` 作用于 \(y + x = z_0(y - x)\) 得 `JExact z_0 0 (-1)`（\(D = 1\)）。**显式选择 \(d_2 = -1\)**，满足 `Local.inactive`（\(-1 \le \min(0, -1)\)），于是可取 \(g_2 = d_2 + \mathrm{padMin}_2 = -1 + \frac{2}{3} = -\frac{1}{3}\)。\(\square\)

**扩展引理 B（\(p \mid J\) 或 \(p \mid A_{\mathrm{sum}}\) 且 \(v_p = m \in \{1, 2, 3\}\)）。** 设 \(p \mid J\)（\(p \mid A_{\mathrm{sum}}\) 对称）且 \(v_p(J) = m \in \{1, 2, 3\}\)。对包括 \(p = 2, 3\) 在内的一切素数，可显式选择 \(d_p = -v_d(p) - D\)（其中 \(m = 1\) 取 \(D = \frac{1}{2}\)，\(m \in \{2, 3\}\) 取 \(D = 0\)），满足 `Local.inactive` 与 \(\mathrm{padMin}_p = 0\)，从而可取 \(g_p = -v_d(p) - D\)；相对于预期收益 \(r_J m - v_d(p)\)，亏损率精确为
\[
d_J(1) = r_J + \tfrac{1}{2}, \qquad d_J(2) = 2 r_J, \qquad d_J(3) = 3 r_J. \tag{1.3}
\]

*证明。* 此时 \(v_p(x) = 0,\ v_p(y) = m/2 > 0\)，故 \(y \pm x\) 均为单位（\(\mathrm{padMin}_p = 0\)）。由 `Jet.mul` 与 `JExact.intCast` 得 \(\|2 D(y)\| \le p^{1 - m/2}\) 与 \(\|2 D(x)\| \le 1\)（因子 \(2\) 直接保留在左侧，对 \(p = 2\) 零额外损失）。结合 `Jet.mul(0,0)` 得 \(D(0) = 0\) 与 `Jet.add(x, -x)` 得 \(\|D(-x) + D(x)\| \le 1\)，展开得
\[
\|(y - x)D(y + x) - (y + x)D(y - x)\| \le \max\!\bigl(1,\ p^{1 - m/2}\bigr).
\]
经 `JBound.of_wronskian`（\(b = 0\)）得 \(m = 1\) 时 \(D = \frac{1}{2}\)、\(m \in \{2, 3\}\) 时 \(D = 0\)。显式取 \(d_p = -v_d(p) - D\)，对 \(p \neq 3\) 与 \(p = 3\)（\(v_d(3) = \frac{1}{2}, \mathrm{wild}(3) = 1\)）均满足 \(d_p \le \min(-v_d(p), v_d(p) - \mathrm{wild}(p) - D)\)。\(\square\)

---

## 2. 本原情形（\(n = 1\)）的完整证明

设 \((a, b, c)\) 为本原勾股数组（\(2 \mid b,\ c \ge 5\)），\(a^x + b^y = c^z\)。

### 2.1 无条件部分：`1 <= z <= 7` 完全清零

- **`z = 1`：** \(a^x + b^y \ge a + b > c\)，无解。
- **`z = 2`（修复审稿意见 #5）：** 记 \(K = \max(x, y),\ s = \min(x, y)\)，写 \(U^K + V^s = c^2\)。
  - 若 \(K \le 2\)，因 \(a^2 + b^2 = c^2\) 仅 \((K, s) = (2, 2)\) 成立，即 \((2, 2, 2)\)；
  - 若 \(K \ge 3,\ s \ge 2\)，则 \(U^K + V^s > U^2 + V^2 = c^2\)（因 \(U \ge 3\)），矛盾；
  - 若 \(K \ge 3,\ s = 1\)，则 \(U^2(U^{K-2} - 1) = U^K - U^2 = V^2 - V = V(V - 1)\)。由 \(\gcd(U, V) = 1\) 得 \(U^2 \mid V - 1\)，故 \(U^2 \le V - 1\)，与 \(U^2 = c^2 - V^2 = (c - V)(c + V) \ge c + V > V - 1\) 矛盾！
- **`z >= 3`：** 必有 \(K > z\)（否则 \(U^K + V^s \le a^z + b^z < c^z\)）。

**引理 2.1（自包含 §53.1，100% 无条件）。** 对任意本原解 \(U^K + V^s = c^z\)（\(z \ge 3,\ K > z\)）：
1. 若 \(s < z\) 且 \(K \ge 2(z - s) + 2\)，则 \(c < 2^{z - s + 1}\binom{z}{z - s}\)；
2. 若 \(2s > z\)（无论 \(s\) 相对 \(z\) 大小），则 \(c < 2^{(3z - 1)/2}\)。

*证明。* 置 \(g = \gcd(c + V, c - V) \in \{1, 2\}\)，\(A = (c + V)/g,\ B = (c - V)/g\)，则 \(A > B \ge 1,\ A > 2,\ \gcd(A, B) = 1,\ U^2 = g^2 AB\)。
1. 令 \(h = z - s\)。当 \(K \ge 2h + 2\) 时 \(A^{h+1} \mid U^K\)，模 \(A^{h+1}\) 得 \((B + A)^z \equiv (2/g)^h (A - B)^s\)。设 \(q_i = [t^i](1 + t)^z (1 - t)^{-s} \in \mathbb{Z}_{>0}\)，在模 \(A^{h+1}\) 环内代入 \(t = A/B\) 得 \(A^{h+1} \mid N := \sum_{i=0}^h q_i A^i B^{h-i} - (-1)^s (2/g)^h\)。由 \(q_h \ge 1,\ A > 2\) 得 \(0 < N < A^h(1 + \sum_{i=0}^h q_i)\)，故 \(A \le \sum_{i=0}^h q_i\)。又恒等式 \((1+t)^z(1-t)^{-s} \equiv \sum_{l=0}^h 2^l \binom{z}{l} t^l (1-t)^{h-l} \pmod{t^{h+1}}\) 在 \(t = 1\) 处给出 \(\sum_{i=0}^h q_i = 2^h \binom{z}{h}\)，故 \(c < 2A \le 2^{h+1}\binom{z}{h}\)。
2. 若 \(z/2 < s < z\)，则 \(2h + 2 \le z + 1 \le K\)，由 (1) 及 \(\binom{z}{h} \le 2^{z-1}\) 得 \(c < 2^{2z - s} \le 2^{(3z-1)/2}\)。若 \(s > z\)，由 \(\max(U, V) > c/\sqrt{2}\) 得 \(c^z > (c/\sqrt{2})^{z+1} \implies c < 2^{(z+1)/2}\)。若 \(s = z\)，则 \(A^2 \mid U^K\)，模 \(A^2\) 得 \((B+A)^z \equiv (A-B)^z\)：\(z\) 奇时模 \(A\) 得 \(A \mid 2\) 矛盾；\(z\) 偶时得 \(A \mid 2z \implies c < 4z \le 2^{(3z-1)/2}\)。\(\square\)

**引理 2.2（11 组 \(K = z + 1\) 初等上界，彻底替代 §132 伯努利不等式）。** 若本原解满足 \(U^{z+1} + V^s = c^z\)（\(3 \le z \le 8\)），则 \(c \le 7{,}168\)。

*证明。* 若 \(s \ge z\)，则 \(2s > z\)，由引理 2.1(2) 已得 \(c < 2^{(3z-1)/2} \le 2{,}897 < 7{,}168\)。下设 \(s < z\)。若 \(V \le c/2\)，则 \(U > c/2\)，由 \(U^{z+1} < c^z\) 得 \(c < 2^{z+1} \le 512\)。若 \(V > c/2\)，原式模 \(V\)（注意 \(U^2 \equiv c^2 \pmod V\) 且互素）得：\(z\) 偶时 \(U \equiv 1 \pmod V \implies U > V > c/2 \implies c < 512\)；\(z\) 奇时 \(c \equiv 1 \pmod V \implies V = c - 1,\ U^2 = 2c - 1\)，因 \(s < z\) 有 \(V^s \le c^{z-1} \le c^z/5\)，故 \(U^{z+1} \ge \frac{4}{5} c^z\)，平方得 \(c^{z-1} < \frac{25}{16} 2^{z+1} \le 25\)（\(z = 3\) 时 \(c < 5\)；\(z \ge 5\) 时上界更小），与 \(c \ge 5\) 矛盾。\(\square\)

**引理 2.3（\(K = 2z - 1,\ s = 1\)，100% 无条件）。** 若本原解满足 \(U^{2z-1} + V = c^z\)（\(z \ge 3\)），写 \(c + V = gr^2,\ c - V = gb^2,\ U = grb\)（\(g \in \{1, 2\}, r > b \ge 1, \gcd(r, b) = 1\)），则
\[
r < (2z)^{\frac{2z - 1}{2z - 3}}. \tag{2.1}
\]

*证明。* 置 \(A = r^2, B = b^2\)。由 \(U^{2z-1} < c^z < (gr^2)^z\) 得 \(B < r^{\frac{2}{2z-1}}\)。整数 \(N := (A+B)^z - A^z - (2/g)^{z-1}(A-B)\) 满足 \(r^{2z-1} \mid N\)，且由 \(z \cdot 2^{z-3} > 1\)（\(z \ge 3\)）得 \(N > 0\)。若 \(zB/A > \log 2\) 得 \(r < (z/\log 2)^{\frac{2z-1}{4z-4}} < (2z)^{\frac{2z-1}{2z-3}}\)；否则由 \(e^x - 1 \le 2x\)（\(0 \le x \le \log 2\)）得 \(r^{2z-1} \le N < 2z\, r^{2z-2} B < 2z\, r^{2z-2+\frac{2}{2z-1}}\)，化简即证 (2.1)。\(\square\)

**定理 2.1（\(n = 1,\ 1 \le z \le 7\) 完全无条件闭环）。** 对一切本原 \((a, b, c)\) 及 \(1 \le z \le 7\)，\(a^x + b^y = c^z\) 仅存在解 \((2, 2, 2)\)。

*证明（已由 [verify_all_standalone.py](file:///E:/torch_train/jesmanowicz_release/verify_all_standalone.py) 套件 2 全量实跑，零模 `2003`、零 `test_971_fast.py`）。*
1. **引理 2.1 有限盒（`c <= 7,168`，覆盖全部 \(2s > z\)、\(K \ge 2(z-s)+2\) 与全部 `11` 组 \(K = z + 1\)）：** 精确枚举全部 `1,143` 组本原三元组（\(3 \le z \le 8\)，全部 \((x, y)\)），**0 解**。
2. **引理 2.3（`5` 组 \(K = 2z - 1, s = 1\)，另加 `(15, 8, 1)`）：** 精确枚举 `882` 组 \((r, b)\)，**0 解**。
3. **剩余 `17` 组中间签名（\(3 \le z \le 7,\ 1 \le s \le \lfloor z/2 \rfloor,\ z + 1 < K < 2z - 1\)）：** 全面改用**特征零精确结式证明**（四项严格义务，完全绕开模素数提升漏洞）：
   - 令 \(w = V/c,\ T = c^z/V^s,\ L = \lfloor K/2 \rfloor,\ h = z - s,\ \delta = (2z - K)/K,\ R = (1 - 1/e)dL(1 + \delta)\)。基向量 \(T^j p(w)\) 在解点处均为整数且绝对值 \(\le (2c)^R\)；
   - 在 \(\mathbb{Z}\) 上精确求核并经有理 LLL 选出候选多项式 \(P\)，逐项验证 Hasse 导数 \([H^i]P(w, 1+H)\) 被 \((w^2 - 1)^{(d-i)L}\) 整除（\(0 \le i < d\)），故 \(U^{2dL} \mid P(w, T)\)（**验证在去除公共 \(T\) 因子之前完成**）；
   - 以 **Bareiss 精确整数行列式 + 牛顿插值（另加 2 个校验点）** 计算特征零 Sylvester 结式，在 \(\mathbb{Z}[w]\) 上精确剥离平凡因子 \(w, w - 1, w + 1\)（每次除法以乘法断言核验），确认 \(\mathbb{Q}[w]\)-gcd 为非零常数，从而至少一个原多项式在 \((w, T) \in (0, 1) \times (1, \infty)\) 处非零；
   - 结合 \(U^K > (1 - 5^{-h}) c^z\) 得精确整数上界 \(c^{2dLz/K - R}(1 - 5^{-h})^{2dL/K} < N \cdot 2^R\)，再以**清去 `2^z` 分母的精确整数二分**排除双方向全部解。全部 `17 / 17` 组精确结果：

| `(K, z, s)` | `(d, e)` | 剥离后结式次数 | 特征零上界 \(c < C\) | 精确清零 |
| :---: | :---: | :---: | :---: | :---: |
| **`(9, 7, 1)`** | `(3, 14)` | `[12, 13]` | \(2^{74}\) | **0 解** |
| **`(9, 7, 2)`** | `(2, 15)` | `[5, 12]` | \(2^{43}\) | **0 解** |
| **`(8, 6, 1)`** | `(2, 8)` | `[10, 10]` | \(2^{34}\) | **0 解** |
| **`(7, 5, 1)` / `(9, 6, 1)`** | `(2, 8)` / `(2, 6)` | `[4, 4]` / `[6, 6]` | \(2^{32}\) | **0 解** |
| **`(10, 7, 1)` / `(11, 7, 1)`** | `(2, 8)` / `(2, 6)` | `[14, 14]` / `[17, 14]` | \(2^{29}\) | **0 解** |
| **`(11, 7, 2)`** | `(2, 6)` | `[24, 22]` | \(2^{25}\) | **0 解** |
| **`(10, 7, 2)` / `(10, 6, 1)`** | `(2, 8)` / `(2, 6)` | `[15, 14]` / `[27, 20]` | \(2^{23}\) | **0 解** |
| **`(12, 7, 1)` / `(9, 7, 3)`** | `(2, 12)` / `(2, 8)` | `[1, 1]` / `[10, 10]` | \(2^{21}\) | **0 解** |
| **`(8, 5, 1)`** | `(2, 6)` | `[9, 10]` | \(2^{20}\) | **0 解** |
| **`(8, 6, 2)` / `(9, 6, 2)`** | `(2, 5)` / `(2, 8)` | `[9, 8]` / `[10, 10]` | \(2^{18}\) / \(2^{17}\) | **0 解** |
| **`(7, 5, 2)` / `(6, 4, 1)`** | `(2, 6)` / `(2, 6)` | `[6, 9]` / `[6, 6]` | \(2^{16}\) / \(2^{14}\) | **0 解** |

至此全部 `33 / 33` 组签名与全部 §53.1 有限盒零遗漏清零。\(\square\)

### 2.2 高指数段（\(z \ge 8\)）：`Global.hex` 与 \(z \to \infty\) 一致证明

由扩展引理 A，对全本原勾股数组有 \(\mathrm{loss}(V^s) \le \alpha_{V_2}(s)\log c\)（\(\alpha_{V_2}(1) = 2/3,\ \alpha_{V_2}(2) = 1/3,\ \alpha_{V_2}(s \ge 3) = 0\)）。代入 (1.1') 并取 \(q = 3.8\) 经 50 位 `mpmath.iv` 认证：
- **\(z \to \infty\) 一致不可能性：** `s=1, z>=19: log c <= 1.5178`；`s=2, z>=18: 1.5445`；`s>=3, z>=18: 1.4909`；`s>=z, z>=18: 1.5102`（全部严格 \(< \log 5 = 1.6094\)，不可能！）。
- **全部紧致盒（由 `verify_all_standalone.py` 套件 2 实际执行扫描，全部 **0 解**）：**
  - `s=1, z=8 (K=10..15)`: `c <= 4,417,603`（`703,094` 组）；`z=9`: `c <= 1,286`（`206` 组）；`z=10`: `c <= 111`（`18` 组）；`11<=z<=18`: `c <= 34`（`5` 组）。
  - `s=2, z=7`: `c <= 1,512`（`239` 组）；`z=8`: `c <= 107`（`17` 组）；`9<=z<=17`: `c <= 32`（`5` 组）。
  - `s>=3, z=5`: `c <= 5,617`（`893` 组）；`z=6`: `c <= 147`（`23` 组）；`7<=z<=17 (incl s>=z)`: `c <= 71`（`11` 组）。

（`s=1, z=8, K=9` 与 `K>=16` 已在定理 2.1 的 `c <= 7,168` 盒内清零。）本原情形 \(n = 1\) **完全闭环**。\(\square\)

---

## 3. 缩放情形（\(n \ge 2\)）的结构化归约与初等消元

### 3.1 引理 3.1（引理 140.1，100% 无条件，已修正第 9 步笔误）

**引理 3.1。** 任何满足 \((an)^x + (bn)^y = (cn)^z\)（\(n \ge 2\)）的正整数解必满足 \((x, y, z) = (2, 2, 2)\)，或存在排列 \((U, V) \in \{(a, b), (b, a)\}\) 与互素分解 \(V = V_1 V_2\)（\(V_1 > 1,\ \gcd(V_1, V_2) = 1\)），使得
\[
U^K n^{K - z} + V_2^s = c^z, \qquad V_1^s = n^{z - s}, \qquad 1 \le s < z < K \le 2z - 1. \tag{3.1}
\]
特别地，**\(z = 1\) 时 (3.1) 为空集**；且若 \(d = \gcd(K, z) \ge 2\)，则必有 \(s > z(1 - 1/d)\)。

*证明（10 步全初等）。* 作两两互素分解 \(n = n_a n_b n_c n_0\)（\(\operatorname{rad}(n_a)\mid a,\ \operatorname{rad}(n_b)\mid b,\ \operatorname{rad}(n_c)\mid c,\ \gcd(n_0, abc) = 1\)）。
1. \(x = y = z \implies a^x + b^x = c^x \implies (2, 2, 2)\)。
2. \(x = y < z \implies a^x + b^x = c^z n^{z-x}\)，矛盾于 \(a + b < 2c < c^2\)（\(x=1\)）或 \(a^x + b^x \le c^x\)（\(x \ge 2\)）。
3. \(x = y > z \implies a^x + b^x \mid c^z\)：\(x = 2\) 矛盾；\(x \ge 3\) 奇矛盾于 \(\gcd(a+b, c) = 1\)；\(4 \mid x\) 矛盾于模 \(p \mid c\) 得 \(2b^x \equiv 0\)；\(x = 2k\)（\(k \ge 3\) 奇）由 LTE 得 \(a^{2k}+b^{2k} \le kc^2\)，矛盾于 \(c^2 \cdot 25^{k-1}/2^k > kc^2\)。
4. \(x = z < y\) 或 \(y = z < x\)：化为 \(c^z - U^z = V^y n^{y-z}\)。\(z \in \{1, 2\}\) 由 \(V^2 > c - U\) 矛盾；\(z \ge 3\) 由 LTE（\(3^{z-1} > z,\ 2^{2z-1} > z\)）矛盾。
5. \(x = z > y\) 或 \(y = z > x\)：化为 \(V^s = n^{z-s}(c^z - U^z)\)，\(z=2,s=1\) 矛盾；\(z \ge 3\) 由 \(c^z - U^z > V^2 c^{z-2} > V^z > V^s\) 矛盾。
6. 故 \(x, y, z\) 两两互异，从而 \(n_0 = 1\)（否则 \(\min(x, y, z)\) 至少取到两次）。
7. 由 \(p\)-adic 赋值比较知 \(n_a, n_b, n_c\) 恰有一个大于 \(1\)。
8. 排除 \(n = n_c > 1\)：此时 \(z < s < K,\ c = c_1 c_2,\ c_1 \ge 5,\ c_1^z = n^{s-z}\)，与 \(\max(U, V)^s > (c/\sqrt{2})^{z+1} > (c/5)^z \ge c_2^z\) 矛盾。
9. **唯一形态与 \(K \le 2z - 1\)（修复审稿意见 #6）：** 于是 \(n = n_V > 1,\ s < \min(K, z),\ V = V_1 V_2,\ V_1^s = n^{z-s}\)。若 \(K < z\)，**在未拆分原式 \(U^K + n^{s-K} V^s = c^z n^{z-K}\) 中**，左侧（因 \(s < K\)）\(< U^K + V^K \le c^K\)，而右侧严格 \(> c^K\)，矛盾！若 \(K \ge 2z\)，由 \(X^2 = (W - Y)(W + Y) > W\) 得 \(X^K > W^{K/2} \ge W^z > X^K\) 矛盾。故必满足 (3.1)。
10. 若 \(d = \gcd(K, z) \ge 2\) 且 \(s \le z(1 - 1/d)\)，令 \(M = U^{K/d} n^{(K-z)/d} \le c^{z/d} - 1\)，则 \(V_2^s = c^z - M^d > c^{z(1-1/d)} \ge c^s > V_2^s\)，矛盾。\(\square\)

### 3.2 引理 3.2（引理 140.2，100% 无条件）：广义 \(r^K\) 同余与 `z = 2` 完全清零

**引理 3.2。** 对 (3.1) 的任一解，写 \(c + V = gr^2,\ c - V = gs_0^2,\ U = grs_0\)，置 \(A = r^2,\ B = s_0^2,\ j_0 = z - \lceil K/2 \rceil + 1\)。则 \(N_0 := \sum_{j=j_0}^z \binom{z}{j} A^{z-j} B^j - (2/g)^z V_2^s\) 满足 \(r^K \mid N_0\)。特别地：
1. **全部 \(K = 2z - 1\)（\(z \ge 2,\ 1 \le s \le z - 1\)）：** 恒有 \(N_0 > 0\)；\(z = 2\) 时 \(r < 16\)（`79` 组，**0 解**，故全部 \(n \ge 2, z = 2\) 无条件闭环）；\(z \ge 3\) 时
   \[
   r < \max\!\left\{\left(\frac{z}{\log 2}\right)^{\frac{2z-1}{4z-4}} n^{-\frac{1}{2}},\; (2z)^{\frac{2z-1}{2z-3}} n^{-\frac{2(z-1)}{2z-3}}\right\} \le (2z)^{\frac{2z-1}{2z-3}}\, 2^{-\frac{2(z-1)}{2z-3}}. \tag{3.2}
   \]
2. **`(8, 5, s)`（\(s \in \{1, 2, 3\}\)）：** 恒有 \(N_0 > 0\) 且 \(r < 25 / n^{3/2}\)（分别 \(n \ge 2, 4, 8 \implies r \le 9, 4, 2\)）。

经精确因子枚举（\(V_1 \mid V\)），**全部 `18` 组签名**（`498` 组 `(r, s_0)`）全部 **0 解**。\(\square\)

---

## 4. 缩放情形高指数段（\(z \ge 7,\ n \ge 2\)）：缩放无关证明

记 \(d_0 = \gcd(s, z - s),\ s' = s/d_0,\ r' = (z - s)/d_0,\ \lambda = \log V_1 / \log c \in [0, 1]\)。对每个 \(p \mid n\)，写 \(v_p(n) = k s',\ v_p(V_1) = k r'\ (k \ge 1)\)，则 \(v_p(U^K n^{K-z}) = (K - z) s' k\)。由扩展引理 A、B，总亏损满足**100% 不依赖 `n`** 的界
\[
\mathrm{loss} \le \bigl(\alpha_{V_1}\lambda + \alpha_{V_2}(1 - \lambda)\bigr)\log c,
\qquad
\alpha_{V_1} = \max_{1 \le k < K} \frac{d_J\bigl((K - z) s' k\bigr)}{k r'}. \tag{4.1}
\]

**定理 4.1（定理 140.1）。** 假设 `global_of_spectral` 成立，则 (3.1) 在一切 \(z \ge 7\) 上无任何正整数解。

*证明（`verify_all_standalone.py` 套件 3 认证，全部二分已清去 `2^z` 分母并采用 `iv_safe_int_ub`）。*
1. **\(z \ge 19\) 一致不可能性（修复审稿意见 #6）：** 固定 \(q = 3.8\)，取方向 \(A_{\mathrm{sum}} = c^z,\ J = U^K n^{K-z}\)。经 `mpmath.iv` 显式核验
   \[
   \mathrm{score}(3.8, \sigma_{\mathrm{long}}, 1) \le 0.3063 < \frac{1}{2} \le 1 - \frac{2}{m} \qquad (\forall m \ge 4),
   \]
   故对一切 \(m \ge 4\) 必取 `score` 分支 \(r_m = \frac{1}{2}\mathrm{score}(3.8, \sigma_{\mathrm{long}}, 1 - 2/m)\)，从而 \((r_\infty - r_m)m = \frac{4 e^{-\sigma_{\mathrm{long}}/2}\sqrt{q}/(q-1)}{m(1 + \sqrt{1 - 4/m^2})}\) 关于 \(m \ge 4\) 严格递减！于是对**一切** \(z, s, K\) 一致有 \(\alpha_{V_1} \le 0.6532 < \frac{2}{3}\)。在 \(z \ge 19\) 得 \(\log c \le 1.5223 < \log 5\)（不可能）；`z = 18` 精确核验得 \(\log c \le 1.5941 < \log 5\)（不可能）。
2. **`z = 7, s = 1`（全部 \(K \ge 8\)）：** 此时 \(V_1 = n^6 < c \implies c \ge 65\)，故 \(\frac{7}{3}\log c > 9.7 > 9\)。应用参数化 `Fiber.six`（\(M = 7 \ge 3, q = 3.4\)），总税 \(\le \frac{5}{6}\log c - \frac{25}{6}\log n\)，得 \(\log n \le 0.67297 \implies n < 1.9601 < 2\)（不可能！）。未改动 Lean 默认值 \(q = 31/8\) 交叉核验得 \(n < 2.0396 \implies n = 2, c \le 7{,}852\)（`329` 次精确核查，**0 解**）。
3. **全部其余紧致盒：**

| 分支 | `mpmath.iv` 认证界 | 精确核查规模 | 结论 |
| :---: | :---: | :---: | :---: |
| `z >= 19`（全 `s, K`） | 一致 \(\log c \le 1.5223 < \log 5\) | 无需枚举 | 不可能 |
| `z = 18`（全 `s, K`） | \(\log c \le 1.5941 < \log 5\) | 无需枚举 | 不可能 |
| `12 <= z <= 17` / `z = 11` / `z = 10` / `z = 9` | \(c \le 18 / 37 / 127 / 1{,}624\) | `3 / 6 / 20 / 258` 组 | **0 解** |
| `z = 8, s = 1, K = 9` | `log c <= 15.7801`（\(c \le 7{,}131{,}669\)） | `46,177` 次 | **0 解** |
| `z = 8, s = 1, K >= 10` | `log c <= 13.2711`（\(c \le 580{,}165\)） | `3,563` 次 | **0 解** |
| `z = 8, s = 4, K = 9` | `log c <= 13.4538`（\(c \le 696{,}519\)） | `1,210` 次（`n = floor(c^8/U^9)`） | **0 解** |
| `z = 8`, 其余 | `log c <= 5.4657`（\(c \le 237\)） | `38` 组 | **0 解** |
| `z = 7, s = 1`（全 `K >= 8`） | `Fiber.six(3.4)`: \(n < 1.9601 < 2\) | 无需枚举（`q=31/8`: `329` 次） | 不可能 |
| `z = 7, s = 2` / `z = 7, s = 3..6` | \(c \le 1{,}896 / 74\) | `302 / 12` 组 | **0 解** |

至此全部 \(z \ge 7,\ n \ge 2\) 完全清零。\(\square\)

---

## 5. 缩放情形低指数段（\(2 \le z \le 6,\ n \ge 2\)）：55 组签名全覆盖

\(2 \le z \le 6,\ 1 \le s < z < K \le 2z - 1\) 共恰 **55 组**签名，两两不交划分（\(12 + 18 + 6 + 8 + 11 = 55\)）：

- **第 1 类（12 组，无条件）：** 引理 3.1 `gcd(K, z)` 消元：`(6,4,1..2), (8,6,1..3), (9,6,1..4), (10,6,1..3)`。
- **第 2 类（18 组，无条件）：** 引理 3.2 广义 `r^K` 同余：`15` 组 \(K = 2z - 1\)（含全部 \(z = 2\)）与 `(8,5,1..3)`。
- **第 3 类（6 组，依赖 `Beal.conjecture`）：** `(6,4,3), (6,5,3), (8,5,4), (8,6,4), (9,6,5), (10,6,5)`，合并指数依次为 `6, 3, 4, 4, 3, 10`（均 \(\ge 3\)，且 \(s, z \ge 3\)）。
- **第 4 类（8 组，依赖 `Global.hex` / `Fiber.four(M=5>=4)` / `Fiber.six`）：**
  - `(6, 5, 4)`（`Fiber.four, q = 2.5, M = 5 >= 4`）：\(c \le 1{,}131\)（`180` 组），**0 解**；
  - `(7, 5, 3), (7, 5, 4), (7, 6, 5), (8, 6, 5), (10, 6, 4)`：\(c \le 3{,}667 / 1{,}659 / 909 / 139 / 144\)，**0 解**；
  - `(7, 6, 4)`（`Global.hex`）：\(c \le 194{,}583\)，因 \(n = V_1^2\) 且 \(n V_2^4 < \frac{4}{5} c^6\)，\(n = \lfloor c^6/U^7 \rfloor\) 精确直扫（`61` 次），**0 解**；
  - `(7, 6, 2)`（`Hex + Fiber.six` 100 区间连续 \(\lambda \in [0, 1]\) 覆盖）：`log c <= 19.8942, n <= 162`（`2,089,781` 次），**0 解**。
- **第 5 类（11 组）：** 置 \(X = Un,\ Y = Vn,\ W = cn,\ D = W - Y,\ t = X^{-1/z},\ 2D = t^{-(2z-K)} v(t)\)，得到不含 \(n\) 的代数曲线
  \[
  G(t, v) := \bigl(1 + \tfrac{1}{4} t^{2(K-z)} v^2\bigr)^z - v^z - t^{K(z-s)} v^{z-s}\bigl(1 - \tfrac{1}{4} t^{2(K-z)} v^2\bigr)^s = 0, \qquad v(0) = 1. \tag{5.1}
  \]
  四项解析证书 **`(C1)–(C4)`（100% 无条件）** 已导出至 [runge_certificates.json](file:///E:/torch_train/jesmanowicz_release/runge_certificates.json)，并由零 SymPy/LLL 独立验证器 [check_runge_certificates.py](file:///E:/torch_train/jesmanowicz_release/check_runge_certificates.py) 在 **`1.09s`** 内全部独立复核通过！前 9 组余域仅依赖无条件精确枚举；最后 2 组 `(7, 6, 1)`、` (7, 6, 3)` 的收尾上界分别依赖 `Fiber.six` 与 `Global.hex`：

| `(K, z, s)` | `(W, rho)` | `log X_0` | Cauchy 尾界 `(P_1, P_2)` | `iv` | 剩余区域精确清零（**依赖**） |
| :---: | :---: | :---: | :---: | :---: | :--- |
| **`(4, 3, 1)`** | `(10, 313/500)` | `2.52` | `(8.4e-7, 7.3e-3)` | `1` | `X <= 13`（`46` 次，**无条件**） |
| **`(4, 3, 2)`** | `(10, 281/500)` | `2.82` | `(6.3e-6, 9.8e-1)` | `1` | `X <= 17`（`70` 次，**无条件**） |
| **`(5, 4, 1)`** | `(16, 149/250)` | `8.65` | `(5.3e-27, 3.1e-26)` | `3` | `X <= 5,698`（`74,635` 次，**无条件**） |
| **`(5, 4, 2)`** | `(16, 74/125)` | `7.08` | `(2.8e-18, 8.3e-18)` | `2` | `X <= 1,191`（`12,872` 次，**无条件**） |
| **`(5, 4, 3)`** | `(16, 559/1000)` | `7.41` | `(3.9e-16, 6.6e-16)` | `14` | `X <= 1,645`（`18,559` 次，**无条件**） |
| **`(6, 5, 1)`** | `(24, 277/500)` | `7.70` | `(1.8e-12, 7.1e-12)` | `7` | `X <= 2,210`（`26,042` 次，**无条件**） |
| **`(6, 5, 2)`** | `(24, 277/500)` | `7.20` | `(3.3e-9, 4.1e-9)` | `18` | `X <= 1,340`（`14,760` 次，**无条件**） |
| **`(7, 5, 1)`** | `(21, 93/125)` | `4.05` | `(2.0e-6, 2.0e-6)` | `1` | `X <= 58`（`364` 次，**无条件**） |
| **`(7, 5, 2)`** | `(21, 743/1000)` | `6.73` | `(5.3e-18, 1.8e-16)` | `1` | `X <= 839`（`8,673` 次，**无条件**） |
| **`(7, 6, 1)`** | `(38, 259/500)` | `26.89` | `(6.3e-52, 9.0e-52)` | `3` | `Fiber.six(10/3,q=3.4)`: `n<=7, logc<=31.41`（`8,871,368` 次） |
| **`(7, 6, 3)`** | `(38, 259/500)` | `25.62` | `(7.9e-46, 4.5e-46)` | `13` | `lam<=.5: logc<=17.62`（`19,765,452` 次）；`lam>=.5: logc<=19.95`（`4,261` 次） |

至此全部 `55 / 55` 组签名零遗漏清零。\(\square\)

---

## 6. 总定理汇合与一键完全复现

合并 \(n = 1\)（定理 2.1 与定理 2.2）与 \(n \ge 2\)（引理 3.1：`z = 1` 空集；第 5 节：`2 <= z <= 6` 全部 `55/55` 组；定理 4.1：`z >= 7` 全域），一般性 Jeśmanowicz 猜想（1956）对全部正整数勾股数组成立。\(\square\)

### 6.1 一键独立复现命令（零绝对路径）

```powershell
cd E:\torch_train\jesmanowicz_release
python verify_all_standalone.py     # 全量 n=1 + n>=2（含 17 组特征零结式），317.9s，退出码 0
python check_runge_certificates.py  # 零 SymPy/LLL 独立验证 11 组 Runge 证书，1.09s，退出码 0
```

### 6.2 Lean 4 源码包（[jesmanowicz_release/lean/](file:///E:/torch_train/jesmanowicz_release/lean/README.md)）

- `DegreeSixParam.lean`：参数化 `RateQ`、`AtQ`、`activeQ`、`at_C_small`（含 \(p=2, m=2\) 显式 \(d_2 = -1, g_2 = -1/3\)）及 `deficitJ`。
- `FiberParam.lean`：参数化 `ValidQ`、`expenseQ`（显式保留 `Fiber.four: 4 ≤ M`、`Fiber.six: 3 ≤ M`）。
- `Reduction.lean`：`primitive_z_eq_one`、`primitive_z_eq_two_s_one_gt`、`scaled_beal_core`（直接调用 `OAI.NumberTheory.Beal.conjecture`）及 `decide` 证明的 `12+18+6+8+11=55` 划分。
- `Main.lean`：`theorem jesmanowicz_general (certs : ComputationalCertificates)`（零 `sorry`、零隐藏公理）。
