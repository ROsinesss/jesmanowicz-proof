# 一般性 Jeśmanowicz 猜想（1956）的完整证明与 Lean 4 形式化概览

> 完整排版的学术论文请查阅同目录下的 [`jesmanowicz_general_proof.pdf`](jesmanowicz_general_proof.pdf)（LaTeX 源码：[`jesmanowicz_general_proof.tex`](jesmanowicz_general_proof.tex)）。

## 主定理

对于任意正整数勾股数组 $(X, Y, W)$（满足 $X^2 + Y^2 = W^2$，包含本原情形与任意正整数缩放倍数 $n = \gcd(X, Y) \ge 1$），指数丢番图方程

$$X^x + Y^y = W^z \qquad (x, y, z \in \mathbb{Z}_{\ge 1})$$

有且仅有唯一正整数解 $(x, y, z) = (2, 2, 2)$。

在 [`lean/Jesmanowicz/Main.lean`](lean/Jesmanowicz/Main.lean) 中，主定理已以**完全无条件（零假设、零 `sorry`、零自定义公理）**的形式通过 Lean 4.34.1 编译验证：

```lean
theorem Jesmanowicz.jesmanowicz_general {X Y W x y z : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hW : 0 < W)
    (hpyth : X ^ 2 + Y ^ 2 = W ^ 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : X ^ x + Y ^ y = W ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2
```

## 证明的四根核心支柱

1. **与缩放因子无关的局部谱高度亏损界**（`DegreeSixParam.lean`、`DegreeSixGlobal.lean`、`FiberParam.lean`、`FiberGlobalParam.lean`、`HexFiberAnalytic.lean`）
   - 将 `github.com/openai/math` 中的 `Global.hex`、`Fiber.four`（要求 $M \ge 4$）与 `Fiber.six`（要求 $M \ge 3$）推广至参数 $q > 1$；
   - 在近似导子框架下建立两条精确的欠满素数局部亏损引理（`at_C_small` 处理 $p \mid C,\ v_p(C) \in \{1, 2\}$，含 $p=2, m=2$ 时 $g_2 = -1/3$；`at_J_small_deficit_bound` 处理 $p \mid A, J,\ v_p \in \{1, 2, 3\}$）；
   - 得到与缩放因子 $n$ 完全无关的总亏损系数，在 $z \ge 19\ (s=1)$ / $z \ge 18\ (s\ge 2)$（本原）与 $z \ge 18$（缩放）处一致推出 $\log c < \log 5$（矛盾），并在 $(z=7, s=1, n\ge 2)$ 处由 `Fiber.six(17/5)` 直接推出 $n < 2$（矛盾）。

2. **初等结构归约、生成函数整除上界与广义同余消元**（`Elementary.lean`、`PrimitiveElementary.lean`、`ScaledElementary.lean`、`Reduction.lean`）
   - **本原情形（$n=1$）**：初等排除 $z = 1, 2$；对 $3 \le z \le 8$，生成函数整除界与 $K = z+1$ 同余界均给出 $c \le 7{,}168$；对 $K = 2z - 1, s = 1$ 推出 $r \le 24$ 并直接排除；对 `small13` 中的 13 组中间签名，6 组由 $\gcd(K, z) \ge 2$ 初等排除，7 组交给 Runge 证书锁定。
   - **缩放情形（$n\ge 2$）**：无条件归约为唯一可能形态 $U^K n^{K-z} + V_2^s = c^z$、$V_1^s = n^{z-s}$、$V_1 > 1$、$\gcd(V_1, V_2) = 1$、$1 \le s < z < K \le 2z - 1$（直接排除 $z = 1$）。$2 \le z \le 6$ 的全部 55 组签名被严格划分为五类不交集合：`gcd12`（12 组）、`rK18`（18 组，含全部 $z = 2$）、`beal6`（6 组，Beal 猜想）、`hexFib8`（8 组，`Hex/Fiber` 有限盒）、`runge11`（11 组，Runge 证书）。

3. **零复分析的精确 $\mathbb{Q}$ 有限多项式 Runge 引擎**（`RungeEngine.lean`、`RungeCerts.lean`）
   - 吸收缩放因子 $n$ 后得到完全不含 $n$ 的平面代数曲线 $G(t, v) = 0$（$t = X^{-1/z}$，$v = 2Dt^{2z-K}$）；
   - 使用显式有理截断多项式与初等实代数余项估计替代复平面 Rouché/Cauchy 积分；
   - 在 Lean 4 内核中以 `native_decide` 认证全部 **16 份**精确有理 `RungeCert` 证书（覆盖全部 11 组 `runge11` 与 7 组本原 `small13`，其中 `(7,5,1)` 与 `(7,5,2)` 共用），无条件锁定 $X < X_0$；
   - 对最后两组大界签名，`(7, 6, 1)` 经 `Fiber.six(17/5)` 钳制至 $n \le 7,\ c \le 4.5 \times 10^{13}$；`(7, 6, 3)` 按 $V_1^2 \le c$ 与 $c < V_1^2$ 两支分别钳制至 $c \le 4.7 \times 10^7\ (n \le 6{,}855)$ 与 $c \le 4.63 \times 10^8$。

4. **四套经完备性证明的尾递归有限扫描器**（`FiniteScan.lean`）
   - `checkPrimSmallC` / `checkScaledSmallC`：小 $c$ 全量幂次比对；
   - `checkFloorOne` 与 `check763HighR`：精确下取整直扫 $n = \lfloor c^z / U^K \rfloor$；
   - `checkNS0Exact`：基于纯代数 Bernoulli 比值单调性的零误差整数二分搜索；
   - `checkXRange`：基于导数严格为正单调性的 $D \in [1, X-1]$ 整数二分搜索。

## Lean 4 模块清单与验证状态

| 模块 | 行数 | 说明 |
|---|---:|---|
| `DegreeSixParam.lean` | 192 | 参数化 `Global.hex` 局部界与两条欠满素数亏损引理 |
| `DegreeSixGlobal.lean` | 1,003 | 参数化 `Global.hex` 全局不等式 |
| `FiberParam.lean` | 58 | 参数化 `Fiber.four` / `Fiber.six` 有效性 |
| `FiberGlobalParam.lean` | 479 | 参数化纤维全局高度定理 |
| `Reduction.lean` | 117 | 55 组低指数签名的五类不交完全划分 |
| `Elementary.lean` | 2,148 | 本原 $z\le 2$、$K=z+1$、缩放结构归约、`beal6` |
| `PrimitiveElementary.lean` | 1,115 | 生成函数整除上界、$K=2z-1$ 排除、`small13` |
| `ScaledElementary.lean` | 652 | `gcd12` 与广义 $r^K$ 同余 `rK18` |
| `HexFiberAnalytic.lean` | 2,106 | 高指数一致不可能性、全部有界盒上界、`(7,6,1)/(7,6,3)` 钳制 |
| `RungeEngine.lean` | 1,377 | 零复分析精确 $\mathbb{Q}$ 有限多项式 Runge 引擎 |
| `RungeCerts.lean` | 408 | 16 份精确有理证书验证 |
| `FiniteScan.lean` | 2,585 | 四套完备有限扫描引擎及 30+ 项 `native_decide` 证书 |
| `Main.lean` | 425 | 总装无条件主定理 `Jesmanowicz.jesmanowicz_general` |
| **合计** | **12,665** | **Lean 4.34.1 + `openai/math` (`0364b3e0`) CI 全绿** |

## 公理与信任边界

- 代码区零 `sorry`、零 `admit`、零自定义 `axiom`。
- 依赖公理：`[propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler]`（后两条来自 `native_decide`）。
- 外部数学地基：`github.com/openai/math`（commit `0364b3e06d1c3b91010358658966a9ae79491f15`）的 `global_of_spectral` 与 `Beal.conjecture`。
- 独立交叉复核：见 [`GITHUB_LEAN_GUIDE.md`](GITHUB_LEAN_GUIDE.md) 及仓库中的 `check_runge_certificates.py`、`verify_all_standalone.py`。
